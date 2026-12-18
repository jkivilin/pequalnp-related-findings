"""Summarise out/edge_q{2,3,5}.tsv (T3 (i), (ii)). Reads only the output files; floating point."""
import sys, math, glob
import numpy as np

W = sys.argv[1]
EPS0 = (0.003, 0.006, 0.0125, 0.025, 0.05, 0.1)


COLS = ["q", "n", "sample", "lambda1", "lambda2", "n23gap", "resid", "sqrtn_max", "PR",
        "mass4L_L3", "mass4L_L4", "gauss_mass4L_L3", "gauss_mass4L_L4"] + \
       [f"frac_eps{e}" for e in EPS0] + [f"gauss_frac_eps{e}" for e in EPS0] + ["secs"]


def load(q):
    """Positional parse (several runs append to one file; header lines are skipped, partial lines dropped).
    mass4L_L3 / L4 are the masses for L = round(n^(1/3)) and round(n^(1/4))."""
    rows = []
    for fn in sorted(glob.glob(f"{W}/out/edge_q{q}*.tsv")):
        for line in open(fn):
            f = line.rstrip("\n").split("\t")
            if f[0] == "q" or len(f) != len(COLS):
                continue
            rows.append(dict(zip(COLS, f)))
    return rows


def gauss_frac(q, e):
    return math.erf(e / math.sqrt(2)) if q == 2 else 1 - math.exp(-e * e)


for q in (2, 3, 5):
    R = load(q)
    ns = sorted(set(int(r["n"]) for r in R))
    print(f"\n=== q = {q} ({'real symmetric, signs' if q == 2 else 'complex Hermitian, q-th roots of unity'}) ===")
    print(f"{'n':>7} {'samp':>5} {'lam1 med':>9} {'n23gap med':>10} {'p10':>6} {'p25':>6} {'min':>7} {'P(<0.25)':>8}"
          f" {'sqrtn*max med':>13} {'max':>6} {'PR med':>7} {'resid max':>9}")
    for n in ns:
        S = [r for r in R if int(r["n"]) == n]
        a = lambda k: np.array([float(r[k]) for r in S])
        gap = a("n23gap")
        print(f"{n:>7} {len(S):>5} {np.median(a('lambda1')):>9.5f} {np.median(gap):>10.3f} {np.percentile(gap,10):>6.3f}"
              f" {np.percentile(gap,25):>6.3f} {gap.min():>7.4f} {np.mean(gap < 0.25):>8.3f} {np.median(a('sqrtn_max')):>13.2f}"
              f" {a('sqrtn_max').max():>6.2f} {np.median(a('PR')):>7.3f} {a('resid').max():>9.1e}")
    print(f"  mass of the 4L largest |v_i|^2: median (max) over samples, against the same-size Gaussian vector median")
    for n in ns:
        S = [r for r in R if int(r["n"]) == n]
        ks = [k for k in S[0] if k.startswith("mass4L_")]
        out = []
        for k in ks:
            v = np.array([float(r[k]) for r in S]); g = np.array([float(r["gauss_" + k]) for r in S])
            L = round(n ** (1 / 3)) if k.endswith("L3") else round(n ** 0.25)
            out.append(f"L={L}: {np.median(v):.4f} ({v.max():.4f}) vs {np.median(g):.4f}")
        print(f"  n={n:>7}  " + "   ".join(out))
    print(f"  fraction of |v_i| < eps0 n^(-1/2): mean over samples [max]; exact Gaussian value in braces")
    for n in ns:
        S = [r for r in R if int(r["n"]) == n]
        out = []
        for e in EPS0:
            v = np.array([float(r[f"frac_eps{e}"]) for r in S])
            out.append(f"{e}: {v.mean():.2e} [{v.max():.1e}] {{{gauss_frac(q, e):.2e}}}")
        print(f"  n={n:>7}  " + "  ".join(out))
