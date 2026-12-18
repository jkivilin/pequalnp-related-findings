"""Summarise out/stability_*.tsv and out/plain_scaling_*.tsv (T3 (iii)). Reads only output files."""
import sys, glob
import numpy as np

W = sys.argv[1]


def load(pattern):
    rows = []
    for fn in sorted(glob.glob(f"{W}/out/{pattern}")):
        hdr = None
        for line in open(fn):
            f = line.rstrip("\n").split("\t")
            if f[0] == "n":
                hdr = f
                continue
            if hdr is None or len(f) != len(hdr):
                continue
            rows.append(dict(zip(hdr, f)))
    return rows


R = load("stability_n*.tsv")
print("T3 (iii) stability (q = 2): fraction of labels changed mod a global flip; mean / median / max over graphs")
print(f"{'n':>5} {'L':>3} {'attack':>7} {'graphs':>6} | {'plain mean':>10} {'med':>6} {'max':>6} | {'maxmin mean':>11} {'med':>6} {'max':>6} | {'opt_noise':>9} {'frac>0.05 plain/maxmin':>22}")
keys = sorted(set((int(r["n"]), int(r["L"]), r["attack"]) for r in R), key=lambda k: (k[0], k[1], ["random", "topv", "greedy"].index(k[2])))
for n, L, at in keys:
    S = [r for r in R if int(r["n"]) == n and int(r["L"]) == L and r["attack"] == at]
    p = np.array([float(r["chg_plain"]) for r in S]); m = np.array([float(r["chg_maxmin"]) for r in S])
    z = np.array([float(r["opt_noise"]) for r in S])
    print(f"{n:>5} {L:>3} {at:>7} {len(S):>6} | {p.mean():>10.3f} {np.median(p):>6.3f} {p.max():>6.3f} | {m.mean():>11.3f} {np.median(m):>6.3f} {m.max():>6.3f} | {z.mean():>9.3f} {np.mean(p > 0.05):>10.2f}/{np.mean(m > 0.05):.2f}")
phi = np.array([float(r["phi_c"]) for r in R]); lam = np.array([float(r["lam1_c"]) for r in R])
print(f"approximate Phi(w_c) / lambda_1: min {np.min(phi/lam):.3f}, median {np.median(phi/lam):.3f}")

P = load("plain_scaling_n*.tsv")
print("\nT3 (iii) supplement: plain top-eigenvector decoder only (q = 2); fraction of labels changed mod a global flip")
print(f"{'n':>7} {'L':>3} {'attack':>7} {'rows':>5} | {'mean':>6} {'median':>6} {'p90':>6} {'max':>6} | {'1-ov^2 med':>10} | {'frac>0.05':>9}")
keys = sorted(set((int(r["n"]), int(r["L"]), r["attack"]) for r in P), key=lambda k: (k[1], ["random", "topv", "greedy"].index(k[2]), k[0]))
for n, L, at in keys:
    S = [r for r in P if int(r["n"]) == n and int(r["L"]) == L and r["attack"] == at]
    c = np.array([float(r["chg_plain"]) for r in S]); o = np.array([float(r["one_minus_ov2"]) for r in S])
    print(f"{n:>7} {L:>3} {at:>7} {len(S):>5} | {c.mean():>6.3f} {np.median(c):>6.3f} {np.percentile(c,90):>6.3f} {c.max():>6.3f} | {np.median(o):>10.4f} | {np.mean(c > 0.05):>9.2f}")
