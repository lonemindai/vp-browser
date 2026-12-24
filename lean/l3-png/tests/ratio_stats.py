"""Recompute the bar-3 summary numbers quoted in REPORT.md from runs/f1/f1_table.tsv.
Usage: python3 -P tests/ratio_stats.py runs/f1/f1_table.tsv"""
import sys, csv
rows = [r for r in csv.DictReader(open(sys.argv[1]), delimiter="\t")]
for g in ("pngsuite", "dlspeed", "speed"):
    rs = [r for r in rows if r["group"] == g]
    if not rs: continue
    q = sorted(float(r["ours/zlib6"]) for r in rs)
    raw = sum(int(r["raw_bytes"]) for r in rs); o = sum(int(r["ours_bytes"]) for r in rs); z = sum(int(r["zlib6_bytes"]) for r in rs)
    le = [r["file"] for r in rs if int(r["ours_bytes"]) <= int(r["zlib6_bytes"])]
    best = min(rs, key=lambda r: float(r["ours/zlib6"])); worst = max(rs, key=lambda r: float(r["ours/zlib6"]))
    print(f"{g}: files={len(rs)} raw={raw} ours={o} zlib6={z} ratio={o/z:.3f} median_ratio={q[len(q)//2]:.3f}")
    print(f"{g}: ours<=zlib6 on {len(le)} files: {' '.join(le)}")
    print(f"{g}: best {best['file']} {best['ours_bytes']} vs {best['zlib6_bytes']} ({best['ours/zlib6']}); worst {worst['file']} {worst['ours_bytes']} vs {worst['zlib6_bytes']} ({worst['ours/zlib6']})")
print("groups present:", sorted(set(r["group"] for r in rows)), "rows:", len(rows))
