#!/usr/bin/env python3
"""Bar 5 runtime negative controls on the shipped binary. Each malformed input has a minimal
well-formed twin (positive control) that must be ACCEPTED, so a parser that rejects everything fails.
Usage: negative_inputs.py BIN OUTDIR"""
import json, subprocess, sys, os
BIN, OUT = sys.argv[1], sys.argv[2]; os.makedirs(OUT, exist_ok=True)
G = b'GET / HTTP/1.1\r\nHost: a\r\n\r\n'
P = lambda hdrs, body=b'': b'POST / HTTP/1.1\r\n' + hdrs + b'\r\n' + body
C = lambda size: b'POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n' + size + b'\r\n'
CASES = [
 # (group, name, input, expected)
 ('bad-crlf', 'request line ends in bare LF', b'GET / HTTP/1.1\nHost: a\r\n\r\n', 'reject'),
 ('bad-crlf', 'field line ends in bare LF', b'GET / HTTP/1.1\r\nHost: a\n\r\n', 'reject'),
 ('bad-crlf', 'all line ends bare LF', b'GET / HTTP/1.1\nHost: a\n\n', 'reject'),
 ('bad-crlf', 'bare CR inside a field value', b'GET / HTTP/1.1\r\nHost: a\rb\r\n\r\n', 'reject'),
 ('bad-crlf', 'status line ends in bare LF', b'HTTP/1.1 200 OK\nContent-Length: 0\r\n\r\n', 'reject'),
 ('bad-crlf', 'header section ends in bare LF', b'GET / HTTP/1.1\r\nHost: a\r\n\n', 'reject'),
 ('bad-crlf', 'chunk data not followed by CRLF', C(b'3') + b'abcX\r\n0\r\n\r\n', 'reject'),
 ('bad-crlf', 'chunk size line ends in bare LF', b'POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n3\nabc\r\n0\r\n\r\n', 'reject'),
 ('bad-crlf', 'positive control: same request with CRLF', G, 'accept'),
 ('conflicting-cl', 'two Content-Length, different values', P(b'Content-Length: 3\r\nContent-Length: 4\r\n', b'abc'), 'reject'),
 ('conflicting-cl', 'two Content-Length, different values (other order)', P(b'Content-Length: 4\r\nContent-Length: 3\r\n', b'abcd'), 'reject'),
 ('conflicting-cl', 'Content-Length list "3, 4"', P(b'Content-Length: 3, 4\r\n', b'abc'), 'reject'),
 ('conflicting-cl', 'Content-Length and Transfer-Encoding', P(b'Content-Length: 3\r\nTransfer-Encoding: chunked\r\n', b'0\r\n\r\n'), 'reject'),
 ('conflicting-cl', 'response: two Content-Length differ', b'HTTP/1.1 200 OK\r\nContent-Length: 1\r\ncontent-length: 2\r\n\r\nab', 'reject'),
 ('conflicting-cl', 'negative Content-Length', P(b'Content-Length: -1\r\n'), 'reject'),
 ('conflicting-cl', 'Content-Length longer than 18 digits', P(b'Content-Length: 1234567890123456789\r\n'), 'reject'),
 ('conflicting-cl', 'positive control: repeated identical Content-Length', P(b'Content-Length: 3\r\nContent-Length: 3\r\n', b'abc'), 'accept'),
 ('conflicting-cl', 'positive control: one Content-Length', P(b'Content-Length: 3\r\n', b'abc'), 'accept'),
 ('conflicting-cl', 'exception, accepted by design: 204 response with two different Content-Length (RFC 9112 6.3: no body, fields ignored)', b'HTTP/1.1 204 No Content\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\n', 'accept'),
 ('oversized-chunk', 'chunk size 2^63 (8000000000000000)', C(b'8000000000000000') + b'x\r\n0\r\n\r\n', 'reject'),
 ('oversized-chunk', 'chunk size 2^64-1 (16 f)', C(b'ffffffffffffffff') + b'x\r\n0\r\n\r\n', 'reject'),
 ('oversized-chunk', 'chunk size 17 hex digits', C(b'10000000000000000') + b'x\r\n0\r\n\r\n', 'reject'),
 ('oversized-chunk', 'chunk size 40 hex digits', C(b'f' * 40) + b'x\r\n0\r\n\r\n', 'reject'),
 ('other', 'truncated chunk: size 0x10 but only 3 data bytes (not an oversized size)', C(b'10') + b'abc\r\n0\r\n\r\n', 'reject'),
 ('oversized-chunk', 'positive control: chunk size 3', C(b'3') + b'abc\r\n0\r\n\r\n', 'accept'),
 ('oversized-chunk', 'positive control: chunk size with leading zeros 0003', C(b'0003') + b'abc\r\n0\r\n\r\n', 'accept'),
 ('other', 'space before colon', b'GET / HTTP/1.1\r\nHost : a\r\n\r\n', 'reject'),
 ('other', 'obs-fold', b'GET / HTTP/1.1\r\nHost: a\r\n b\r\n\r\n', 'reject'),
 ('other', 'NUL in field value', b'GET / HTTP/1.1\r\nHost: a\x00b\r\n\r\n', 'reject'),
 ('other', 'trailing bytes after Content-Length body', P(b'Content-Length: 1\r\n', b'ab'), 'reject'),
 ('other', 'bad version HTTP/1.10', b'GET / HTTP/1.10\r\n\r\n', 'reject'),
]
p = os.path.join(OUT, 'neg_inputs.hex')
open(p, 'w').write(''.join(c[2].hex() + '\n' for c in CASES))
out = subprocess.run([BIN, 'corpus', p], capture_output=True, text=True, check=True).stdout.splitlines()
assert len(out) == len(CASES)
lines, bad = [], 0
for (g, n, raw, exp), o in zip(CASES, out):
    r = json.loads(o)
    got = 'accept' if (r['ok'] and r['rest'] == '') else 'reject'
    why = bytes.fromhex(r['err']).decode() if not r['ok'] else ('trailing bytes' if r['rest'] else '')
    ok = got == exp
    bad += not ok
    lines.append('%s %-16s expect=%s got=%s %s | %s | input=%r' % ('OK  ' if ok else 'FAIL', g, exp, got, n, why, raw[:90]))
lines.append('NEGATIVE-INPUTS total=%d as_expected=%d unexpected=%d rejects_expected=%d accepts_expected=%d' % (
    len(CASES), len(CASES) - bad, bad, sum(c[3] == 'reject' for c in CASES), sum(c[3] == 'accept' for c in CASES)))
open(os.path.join(OUT, 'negative_inputs.txt'), 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
sys.exit(1 if bad else 0)
