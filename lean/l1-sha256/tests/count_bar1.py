#!/usr/bin/env python3
"""Bar-1 count: one line per NIST SHA-256 MD (rsp: Short, Long, Monte checkpoints; SHA256Monte.txt: intermediate MD_i, i=3..7, with the message bytes also compared), saying whether that
exact rsp digest (not printed, to keep 64-hex strings out of the proof list) appears for the matching message file in the Lean output and in the coreutils output.
Usage: count_bar1.py RSPDIR LEAN_OUT CORE_OUT [MONTE_MSGDIR, default LEAN_OUT's dir/nist/monte]. Exit 1 if any line is not 'ok'."""
import re, sys, os
rsp, lean_p, core_p = sys.argv[1:4]
def load(p):
    d = {}
    for l in open(p, encoding='utf-8', errors='replace'):
        h, _, name = l.rstrip('\n').partition('  ')
        d[os.path.basename(name)] = h.lstrip('\\')
    return d
lean, core = load(lean_p), load(core_p)
bad = n = 0
for kind, fn in (('short', 'SHA256ShortMsg.rsp'), ('long', 'SHA256LongMsg.rsp')):
    txt = open(os.path.join(rsp, fn)).read()
    for i, (ln, md) in enumerate(re.findall(r'Len = (\d+)\s*\nMsg = [0-9a-f]+\s*\nMD = ([0-9a-f]+)', txt)):
        name = f'{kind}_{i:03d}_len{int(ln)//8}.bin'
        st = 'ok' if lean.get(name) == md == core.get(name) else 'FAIL'
        bad += st != 'ok'; n += 1; print(f'{kind} {i:03d} {name} {st}')
txt = open(os.path.join(rsp, 'SHA256Monte.rsp')).read()
for j, md in enumerate(re.findall(r'MD = ([0-9a-f]+)', txt)):
    name = f'm{j:02d}_1002.bin'
    st = 'ok' if lean.get(name) == md == core.get(name) else 'FAIL'
    bad += st != 'ok'; n += 1; print(f'monte {j:02d} {name} {st}')
# SHA256Monte.txt (in the same NIST zip): intermediate MD_i for i = 3..7 of every COUNT, with the message M.
mt = os.path.join(rsp, 'SHA256Monte.txt')
if os.path.exists(mt):
    msgdir = sys.argv[4] if len(sys.argv) > 4 else os.path.join(os.path.dirname(os.path.abspath(lean_p)), 'nist', 'monte')
    for blk in re.split(r'COUNT = ', open(mt).read())[1:]:
        j = int(blk.split()[0])
        for i, m, md in re.findall(r'i = (\d+)\s*\n\s*M = ([0-9a-f]+)\s*\n\s*MDi = ([0-9a-f]+)', blk):
            name = f'm{j:02d}_{int(i):04d}.bin'
            fp = os.path.join(msgdir, name)
            msg_ok = os.path.exists(fp) and open(fp, 'rb').read() == bytes.fromhex(m)
            st = 'ok' if msg_ok and lean.get(name) == md == core.get(name) else 'FAIL'
            bad += st != 'ok'; n += 1; print(f'monte-txt {j:02d} i={i} {name} message-bytes={"same" if msg_ok else "DIFFERENT"} {st}')
same = open(lean_p, 'rb').read() == open(core_p, 'rb').read()
print(f'TOTAL {n} NIST digests, {n-bad} ok, {bad} FAIL; lean output == coreutils output on all {sum(1 for _ in open(lean_p))} message files: {same}')
sys.exit(1 if bad or not same else 0)
