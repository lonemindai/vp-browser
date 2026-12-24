"""VP-L1 test input generator / checker (run with python3 -I).
gen  RSPDIR OUTDIR : write every SHA256ShortMsg/LongMsg message and every SHA256Monte inner message
                     (100 x 1000 = 100,000) as a file; write expected.txt = '<MD>  <path>' from the .rsp
                     for Short/Long and for the 100 Monte checkpoints. Monte inner messages are chained
                     with hashlib; the chain is validated against all 100 rsp checkpoints before writing.
check EXPECTED OUTPUT [RSPTAMPER] : every expected line must appear verbatim in OUTPUT; prints counts.
"""
import sys, os, re, hashlib

def parse(fn):
    recs, cur = [], {}
    for line in open(fn):
        line = line.strip()
        m = re.match(r'^(\w+) = (\w*)$', line)
        if m:
            cur[m.group(1)] = m.group(2)
            if m.group(1) == 'MD':
                recs.append(cur); cur = {}
    return recs

def gen(rsp, out):
    os.makedirs(out, exist_ok=True)
    exp = []
    for kind in ('Short', 'Long'):
        for i, r in enumerate(parse(f'{rsp}/SHA256{kind}Msg.rsp')):
            L = int(r['Len']); assert L % 8 == 0
            msg = bytes.fromhex(r['Msg'])[:L // 8]
            p = f'{out}/{kind.lower()}_{i:03d}_len{L//8}.bin'
            open(p, 'wb').write(msg)
            exp.append(f"{r['MD']}  {p}")
    seed_txt = open(f'{rsp}/SHA256Monte.rsp').read()
    seed = bytes.fromhex(re.search(r'Seed = (\w+)', seed_txt).group(1))
    cps = [r['MD'] for r in parse(f'{rsp}/SHA256Monte.rsp')]
    assert len(cps) == 100
    md_dir = f'{out}/monte'; os.makedirs(md_dir, exist_ok=True)
    for j in range(100):
        a = b = c = seed
        for i in range(3, 1003):
            m = a + b + c
            p = f'{md_dir}/m{j:02d}_{i:04d}.bin'
            open(p, 'wb').write(m)
            a, b, c = b, c, hashlib.sha256(m).digest()
        assert c.hex() == cps[j], f'monte generator mismatch at checkpoint {j}'
        exp.append(f'{cps[j]}  {md_dir}/m{j:02d}_1002.bin')
        seed = c
    open(f'{out}/expected.txt', 'w').write('\n'.join(exp) + '\n')
    nfiles = sum(len(fs) for _, _, fs in os.walk(out)) - 1
    print(f'gen: {len(exp)-100} Short/Long vectors + 100 Monte checkpoints; {nfiles} message files; '
          f'Monte generator agrees with all 100 rsp checkpoints')

def check(expected, output):
    have = set(open(output).read().splitlines())
    exp = open(expected).read().splitlines()
    miss = [e for e in exp if e not in have]
    print(f'check: {len(exp)} expected rsp lines, {len(exp)-len(miss)} found verbatim in {os.path.basename(output)}, {len(miss)} fails')
    for e in miss[:5]: print('  FAIL', e)
    return 1 if miss else 0

if __name__ == '__main__':
    if sys.argv[1] == 'gen': gen(sys.argv[2], sys.argv[3])
    else: sys.exit(check(sys.argv[2], sys.argv[3]))
