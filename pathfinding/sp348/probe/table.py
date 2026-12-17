"""Tabulates out/*.json: for each f, the exact monotone sizes of f, of its slices band f a 1 and of the
two-layer bands band f a 2, with the comparison B2(a) against S(a) + S(a+1)."""
import json, glob, collections, sys
R = {}
for p in glob.glob("out/*.json"):
    d = json.load(open(p)); R[d["name"]] = d
def show(d):
    if d is None: return "-"
    if d["size"] is not None and not d["open"]: return str(d["size"])
    lo = max(d["refuted"], default=0) + 1 if not d["open"] else min(d["open"])
    return f"[{lo},{d['size'] if d['size'] is not None else '?'}]"
def val(d):
    return d["size"] if d is not None and d["size"] is not None and not d["open"] else None
names = sorted({k.rsplit("_a", 1)[0] for k in R if "_a" in k} | {k[:-5] for k in R if k.endswith("_full")})
print("| f | n | C+(f) | a | slice a | slice a+1 | band a,2 | band - max slice | band - sum |")
print("|---|---|---|---|---|---|---|---|---|")
stats = collections.Counter()
for nm in names:
    full = R.get(nm + "_full"); n = (full or next(v for k, v in R.items() if k.startswith(nm)))["n"]
    for a in range(1, n):
        s1, s2, b = R.get(f"{nm}_a{a}_w1"), R.get(f"{nm}_a{a+1}_w1"), R.get(f"{nm}_a{a}_w2")
        if b is None: continue
        v1, v2, vb = val(s1), val(s2), val(b)
        dm = vb - max(v1, v2) if None not in (v1, v2, vb) else None
        ds = vb - (v1 + v2) if None not in (v1, v2, vb) else None
        if dm is not None:
            stats["rows"] += 1; stats["band <= max slice"] += dm <= 0; stats["band > sum"] += ds > 0
            stats["band < max slice"] += dm < 0
        print(f"| {nm} | {n} | {show(full)} | {a} | {show(s1)} | {show(s2)} | {show(b)} | {'' if dm is None else dm} | {'' if ds is None else ds} |")
print()
print(dict(stats))
