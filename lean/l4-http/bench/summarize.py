#!/usr/bin/env python3
"""Medians of bench.log -> MB/s per parser per input set, and the ratio to the Lean parser."""
import re, sys, statistics, collections
rows = collections.defaultdict(list)
for l in open(sys.argv[1]):
    m = re.match(r'(\w+) (\w+) round=(\d+) inputs=(\d+) bytes_per_pass=(\d+) passes=(\d+) ok_parses=(\d+) ns=(\d+)', l)
    if m:
        s, who, r, n, b, p, ok, ns = m.groups()
        rows[(s, who)].append((int(b) * int(p) / (int(ns) / 1e9) / 1e6, int(ok) / int(p), int(n), int(b)))
out = []
for s in ('corpus', 'big'):
    lean = statistics.median(x[0] for x in rows[(s, 'lean')])
    for who in ('lean', 'http_parser', 'llhttp'):
        v = rows[(s, who)]
        med = statistics.median(x[0] for x in v)
        # the big-body set is zero-copy C vs a materialising Lean parser: no ratio is printed for it (REPORT.md Bar 6)
        ratio = 'x_vs_lean=%.1f' % (med / lean) if s == 'corpus' else 'x_vs_lean=n/a (not comparable: zero-copy C)'
        out.append('%-6s %-11s rounds=%d inputs=%d bytes/pass=%d accepted/pass=%g median=%.1f MB/s min=%.1f max=%.1f  %s'
                   % (s, who, len(v), v[0][2], v[0][3], v[0][1], med, min(x[0] for x in v), max(x[0] for x in v), ratio))
print('\n'.join(out))
