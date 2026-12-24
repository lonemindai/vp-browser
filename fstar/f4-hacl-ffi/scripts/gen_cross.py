"""Write N random inputs for the bar-4 cross-check. Seeded (reproducible): random.Random(SEED).
Lengths: 0..64 exhaustive-ish edge region, block boundaries 55/56/63/64/65/119/120/127/128 (+multiples), and
uniform 0..200000. Usage: gen_cross.py OUTDIR N SEED  -> OUTDIR/in_00000.bin ... and OUTDIR/list.txt"""
import os, random, sys
out, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
r = random.Random(seed); os.makedirs(out, exist_ok=True)
edge = list(range(0, 130)) + [k * 64 + d for k in range(2, 40) for d in (-9, -8, -1, 0, 1)]
lens = [edge[i] if i < len(edge) else r.randrange(0, 200001) for i in range(n)]
names = []
for i, L in enumerate(lens):
    p = os.path.join(out, f'in_{i:05d}.bin')
    with open(p, 'wb') as f: f.write(r.randbytes(L))
    names.append(p)
open(os.path.join(out, 'list.txt'), 'w').write('\n'.join(names) + '\n')
print(f'wrote {n} files, seed {seed}, total bytes {sum(lens)}, min {min(lens)} max {max(lens)}, distinct lengths {len(set(lens))}')
