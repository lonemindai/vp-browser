#!/usr/bin/env python3
"""VP-L4 conformance: run httpparse on the nodejs/http-parser test.c corpus and compare
with the expected results recorded in that corpus.

Corpus (dumped from the C tables by tests/dump/dumper.c, never hand-edited):
  tests/dump/messages.jsonl  74 `struct message` cases (requests[] + responses[]): expected ACCEPT
                             with method/url/status/reason/version/headers/body/chunk lengths/upgrade
  tests/dump/simple.jsonl    71 test_simple()/test_simple_type() cases: expected HPE_* code
                             (HPE_OK = accept, anything else = reject)
Usage: conformance.py BIN OUTDIR
"""
import json, subprocess, sys, os, collections

HERE = os.path.dirname(os.path.abspath(__file__))
BIN, OUT = sys.argv[1], sys.argv[2]
os.makedirs(OUT, exist_ok=True)

msgs = [json.loads(l) for l in open(os.path.join(HERE, 'dump/messages.jsonl'))]
simp = [json.loads(l) for l in open(os.path.join(HERE, 'dump/simple.jsonl'))]
cases = msgs + simp

def run(raws):
    p = os.path.join(OUT, 'inputs.hex')
    with open(p, 'w') as f:
        for r in raws:
            f.write(r + '\n')
    out = subprocess.run([BIN, 'corpus', p], capture_output=True, text=True, check=True).stdout
    res = [json.loads(l) for l in out.splitlines()]
    assert len(res) == len(raws), (len(res), len(raws))
    return res

def h2b(h):
    return bytes.fromhex(h)

# Parse every input as a stream: messageP repeatedly until the input is used up (pipelining).
# Harness rule (RFC 9112 §2.2): CRLFs left over between/after messages are empty lines, not a message.
def only_crlf(h):
    return len(h) > 0 and len(h) % 4 == 0 and all(h[i:i+4] == '0d0a' for i in range(0, len(h), 4))

def stream(raw_hex):
    msgs_out, rest = [], raw_hex
    while True:
        if only_crlf(rest):
            return msgs_out or [{'ok': True, 'rest': ''}]
        r = run_cache(rest)
        msgs_out.append(r)
        if not r['ok'] or r['rest'] == '' or r['rest'] == rest:
            return msgs_out
        rest = r['rest']

_cache = {}
def run_cache(h):
    if h not in _cache:
        _cache[h] = run([h])[0]
    return _cache[h]

# first pass in one batch (speed)
first = run([c['raw'] for c in cases])
for c, r in zip(cases, first):
    _cache[c['raw']] = r

rows = []
for i, c in enumerate(cases):
    name = bytes.fromhex(c['name']).decode('latin1') if c['kind'] == 'message' else 'simple#%d' % (i - len(msgs))
    raw = h2b(c['raw'])
    r = _cache[c['raw']]
    if c['kind'] == 'message':
        expect = 'accept'
        diffs = []
        if not r['ok']:
            verdict = 'FALSE-REJECT'
            diffs.append('error: ' + h2b(r['err']).decode())
        else:
            if c['upgrade'] is not None:
                if r['rest'] != c['upgrade']:
                    diffs.append('upgrade rest %r != %r' % (h2b(r['rest'])[:40], h2b(c['upgrade'])[:40]))
            elif r['rest'] != '' and not only_crlf(r['rest']):
                # pipelined input in a table case: parse the rest too
                more = stream(r['rest'])
                if not all(m['ok'] for m in more):
                    diffs.append('trailing bytes not a message: %r' % h2b(r['rest'])[:40])
            if c['type'] == 0:
                if r['kind'] != 'request': diffs.append('kind')
                else:
                    if h2b(r['method']).decode('latin1') != c['method']: diffs.append('method %s != %s' % (h2b(r['method']), c['method']))
                    if r['target'] != c['url']: diffs.append('url %r != %r' % (h2b(r['target']), h2b(c['url'])))
            else:
                if r['kind'] != 'response': diffs.append('kind')
                else:
                    if r['code'] != c['status_code']: diffs.append('code %d != %d' % (r['code'], c['status_code']))
                    if r['reason'] != c['response_status']: diffs.append('reason %r != %r' % (h2b(r['reason']), h2b(c['response_status'])))
            if r.get('major') != c['http_major'] or r.get('minor') != c['http_minor']:
                diffs.append('version %s.%s != %s.%s' % (r.get('major'), r.get('minor'), c['http_major'], c['http_minor']))
            # http-parser reports trailer fields through the same header callbacks, after the
            # header fields; compare our headers ++ trailers with its header list.
            got_h = r['headers'] + r['trailers']
            if got_h != c['headers']:
                diffs.append('headers %r != %r' % ([(h2b(a), h2b(b)) for a, b in got_h], [(h2b(a), h2b(b)) for a, b in c['headers']]))
            if r['body'] != c['body']:
                diffs.append('body %r != %r' % (h2b(r['body'])[:60], h2b(c['body'])[:60]))
            # whenever the C table lists chunks, ours must list the same lengths; a non-chunked
            # result (chunks = None) against a chunked table entry is a disagreement too.
            if c['num_chunks_complete'] > 0:
                if r['chunks'] != c['chunk_lengths']:
                    diffs.append('chunks %r != %r' % (r['chunks'], c['chunk_lengths']))
            verdict = 'PASS' if not diffs else 'FIELD-MISMATCH'
    else:
        expect = 'accept' if c['err'] == 'HPE_OK' else 'reject'
        ss = stream(c['raw'])
        got_accept = all(m['ok'] for m in ss)
        diffs = [] if got_accept else ['error: ' + h2b(ss[-1]['err']).decode()]
        if expect == 'accept':
            verdict = 'PASS' if got_accept else 'FALSE-REJECT'
        else:
            verdict = 'PASS' if not got_accept else 'FALSE-ACCEPT'
            if got_accept: diffs = ['accepted; expected %s' % c['err']]
            else: diffs = ['rejected (%s); expected %s' % (h2b(ss[-1]['err']).decode(), c['err'])]
    rows.append(dict(i=i, kind=c['kind'], name=name, type=c['type'], expect=expect, verdict=verdict,
                     detail='; '.join(diffs), raw=raw.decode('latin1')))

with open(os.path.join(OUT, 'results.jsonl'), 'w') as f:
    for r in rows:
        f.write(json.dumps(r) + '\n')

cnt = collections.Counter((r['kind'], r['expect'], r['verdict']) for r in rows)
lines = ['CONFORMANCE corpus=nodejs/http-parser test.c commit=ec8b5ee63f0e51191ea43bb0c6eac7bfbff3141d cases=%d' % len(rows)]
for k in sorted(cnt):
    lines.append('%s expect=%s %s %d' % (k[0], k[1], k[2], cnt[k]))
acc_exp = [r for r in rows if r['expect'] == 'accept']
rej_exp = [r for r in rows if r['expect'] == 'reject']
lines.append('expected-accept %d: PASS %d, disagree %d' % (len(acc_exp), sum(r['verdict'] == 'PASS' for r in acc_exp), sum(r['verdict'] != 'PASS' for r in acc_exp)))
lines.append('expected-reject %d: PASS (rejected) %d, disagree %d' % (len(rej_exp), sum(r['verdict'] == 'PASS' for r in rej_exp), sum(r['verdict'] != 'PASS' for r in rej_exp)))
lines.append('TOTAL agree %d / %d, disagree %d' % (sum(r['verdict'] == 'PASS' for r in rows), len(rows), sum(r['verdict'] != 'PASS' for r in rows)))
lines.append('== DISAGREEMENTS (every one) ==')
for r in rows:
    if r['verdict'] != 'PASS':
        lines.append('[%d] %s %s expect=%s %s | %s | input=%r' % (r['i'], r['kind'], r['name'], r['expect'], r['verdict'], r['detail'], r['raw'][:160]))
open(os.path.join(OUT, 'summary.txt'), 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
