import sys, statistics as st, collections
rows=collections.defaultdict(list)
for ln in open(sys.argv[1]):
    d=dict(kv.split('=',1) for kv in ln.split())
    if d['warmup']=='1': continue
    rows[(d['tag'],d['impl'])].append(d)
print("median seconds over timed rounds (warm-up excluded); min-max in brackets")
print(f"{'set':5} {'impl':18} {'rounds':>6} {'insert':>22} {'lookup(hit)':>22} {'lookup(miss)':>22} {'ins+lookup':>10}  check")
med={}
for tag in ('N1M','N10M'):
    for impl in ('cpp-std-map','lean-vrb','lean-std-treemap'):
        R=rows.get((tag,impl));
        if not R: continue
        cols=[]
        for ph in ('insert_ns','lookup_ns','miss_ns'):
            xs=[int(r[ph])/1e9 for r in R]; cols.append((st.median(xs),min(xs),max(xs)))
        med[(tag,impl)]=cols
        chk=sorted(set(f"size={r['size']} hits={r['hits']} sum={r['sum']} misshits={r['misshits']}"+(f" height={r['height']} rb_ok={r['rb_ok']} bst_ok={r['bst_ok']}" if 'height' in r else '') for r in R))
        print(f"{tag:5} {impl:18} {len(R):>6} "+" ".join(f"{m:7.3f} [{a:.3f}-{b:.3f}]" for m,a,b in cols)+f" {cols[0][0]+cols[1][0]:10.3f}  {' | '.join(chk)}")
print("\nratio lean-vrb / cpp-std-map (medians):")
for tag in ('N1M','N10M'):
    if (tag,'lean-vrb') in med and (tag,'cpp-std-map') in med:
        a=med[(tag,'lean-vrb')]; b=med[(tag,'cpp-std-map')]
        print(f"{tag}: insert {a[0][0]/b[0][0]:.2f}x  lookup(hit) {a[1][0]/b[1][0]:.2f}x  lookup(miss) {a[2][0]/b[2][0]:.2f}x  insert+lookup {(a[0][0]+a[1][0])/(b[0][0]+b[1][0]):.2f}x")
