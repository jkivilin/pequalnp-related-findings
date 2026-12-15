"""summary.py: one line per (n, k) from out/analysis_allk.txt style runs of analyze.run."""
import sys
sys.argv = [sys.argv[0]]
import importlib.util
spec = importlib.util.spec_from_file_location("an", "/home/jussi/sources/pequalnp/side-project324_workdir/num/analyze.py")
an = importlib.util.module_from_spec(spec); spec.loader.exec_module(an)
import glob, os, re
rows = []
for fn in sorted(glob.glob(an.D + "poly*_k*.lev") + glob.glob(an.D + "poly2[23].lev")):
    name = os.path.basename(fn)[:-4]
    txt = an.run(name)
    m = re.search(r"n=(\d+) k=(\d+)\s+M2/2\^n=([\d.]+)\s+Sigma/2\^n=([\d.]+)", txt)
    xs = re.search(r"class x\^\(\+-j\).*share of Sigma ([\d.]+)", txt).group(1)
    rho = re.search(r"rho_j = .*\n\s+(.*)", txt).group(1)
    rj = {int(a): float(b) for a, b in (p.split(":") for p in rho.split())}
    n = int(m.group(1))
    from math import comb
    bulk = [j for j in rj if comb(n, j) >= 0.01 * 2 ** n and j >= 0.35 * n]
    dev = max(abs(rj[j] - 1) for j in bulk)
    dev45 = max(abs(rj[j] - 1) for j in rj if comb(n, j) >= 0.01 * 2 ** n and j >= 0.45 * n)
    E = re.search(r"max_j E_j / n = ([\d.]+)", txt).group(1)
    rows.append((n, int(m.group(2)), float(m.group(3)), float(m.group(4)), float(xs), dev45, dev, float(E)))
print("levels with mass C(n,j)/2^n >= 1%: max|rho_j - 1| over j >= 0.45n and over j >= 0.35n")
print("n  k   M2/2^n  Sigma/2^n  share(x^+-j)  dev(0.45n)  dev(0.35n)  max_j E_j/n")
for r in sorted(set(rows)):
    print("%2d %2d  %.4f  %.4f   %.4f       %.4f      %.4f      %.3f" % r)
