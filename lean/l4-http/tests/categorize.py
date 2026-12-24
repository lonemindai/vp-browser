#!/usr/bin/env python3
"""Give every conformance disagreement a cause; refuse to finish if any disagreement is unassigned
or any assignment names a case that agrees. Usage: categorize.py logs/conf"""
import json, sys, os, collections
CAUSES = {
 'A': 'obs-fold (line folding) rejected: RFC 9112 §5.2 lets a server reject it with 400; http-parser unfolds it',
 'B': 'bare LF line end rejected (RFC 9112 §2.2 MAY accept; this parser requires CRLF by design, bar 5)',
 'C': 'start line without an HTTP-version, or a non-HTTP protocol name (HTTP/0.9 style, ICE/1.0): out of scope',
 'D': 'Transfer-Encoding other than the single coding "chunked" (scope limit, named in REPORT)',
 'E': 'both Transfer-Encoding and Content-Length: rejected (RFC 9112 §6.1 allows it; request-smuggling defence); http-parser accepts with its allow_chunked_length flag',
 'F': 'trailing OWS stripped from the field value per RFC 9112 §5 / RFC 9110 §5.5; http-parser keeps "219  "',
 'G': 'CONNECT: http-parser hands everything after the header section to a tunnel; this parser has no CONNECT/upgrade mode and reads the Content-Length body (scope limit)',
 'H': '1xx response: RFC 9112 §6.3 rule 1 says it has no body; http-parser reads a body after 101 when Content-Length/Transfer-Encoding is present',
 'I': 'truncated input: http-parser test_simple reports HPE_OK because no error has occurred yet at EOF; parse() here requires one complete message',
 'J': 'method not in http-parser\'s fixed method table: RFC 9110 §9.1 allows any token as a method, so this parser accepts it',
}
ASSIGN = {19:'C',41:'C',21:'A',32:'A',33:'A',35:'A',43:'A',79:'A',142:'A',50:'B',42:'D',73:'D',44:'E',45:'F',37:'G',68:'H',69:'H',
          75:'I',94:'I',95:'I',129:'J',130:'J',131:'J',132:'J',133:'J',134:'J',135:'J',136:'J',137:'J',138:'J',139:'J'}
SECOND = {32:'B (input also uses bare LF)', 43:'D (folded value is "deflate, chunked")'}
d = sys.argv[1]
rows = [json.loads(l) for l in open(os.path.join(d, 'results.jsonl'))]
dis = [r for r in rows if r['verdict'] != 'PASS']
bad = [r['i'] for r in dis if r['i'] not in ASSIGN] + [i for i in ASSIGN if rows[i]['verdict'] == 'PASS']
if bad:
    sys.exit('UNASSIGNED or WRONG: %r' % bad)
out = ['# Every disagreement, with its cause', '', 'corpus nodejs/http-parser test.c @ ec8b5ee6; %d cases, %d disagreements, all assigned' % (len(rows), len(dis)), '']
cnt = collections.Counter(ASSIGN[r['i']] for r in dis)
out.append('| cause | count | meaning |'); out.append('|---|---|---|')
for k in sorted(CAUSES):
    out.append('| %s | %d | %s |' % (k, cnt.get(k, 0), CAUSES[k]))
out.append('')
out.append('| case | name | expected | got | cause | detail |'); out.append('|---|---|---|---|---|---|')
for r in dis:
    c = ASSIGN[r['i']] + ((' + ' + SECOND[r['i']]) if r['i'] in SECOND else '')
    out.append('| %d | %s | %s | %s | %s | %s |' % (r['i'], r['name'].replace('|', '/'), r['expect'], r['verdict'], c, r['detail'][:150].replace('|', '/')))
open(os.path.join(d, 'disagreements.md'), 'w').write('\n'.join(out) + '\n')
print('\n'.join(out[:16]))
