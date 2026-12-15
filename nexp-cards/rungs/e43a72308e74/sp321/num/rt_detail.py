#!/usr/bin/env python3
"""python3 -I rt_detail.py n basis T: list all t with R(t) >= T (basis: polynomial | normal-I), with log_x t,
R, the unit-column count, LB, and for the polynomial basis the shortest representation found among
t = x^a, x^a (1 + x^b), x^a / (1 + x^b)  (|a|, |b| < 2n)."""
import sys, os, subprocess
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {8: 0x11d, 10: 0x409, 12: 0x1053, 14: 0x4443, 16: 0x1100b, 18: 0x40081, 20: 0x100009}
n = int(sys.argv[1]); bname = sys.argv[2]; T = float(sys.argv[3])
q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
for i in range(N):
    exp[i] = v; v <<= 1
    if v & q: v ^= POLY[n]
exp[N:] = exp[:N]; log = [0] * q
for i in range(N): log[exp[i]] = i
if bname == "polynomial": B = [exp[i] for i in range(n)]
else:
    p = n + 1; B = [exp[(N // p * k) % N] for k in range(1, n + 1)]
os.makedirs(os.path.join(HERE, "tmp"), exist_ok=True)
bf = os.path.join(HERE, "tmp", "bd_%d_%s.txt" % (n, bname))
open(bf, "w").write("\n".join("%x" % b for b in B) + "\n")
out = subprocess.run([os.path.join(HERE, "bin", "rt"), str(n), hex(POLY[n]), bf], check=True, capture_output=True, text=True).stdout
rows = [[int(x) for x in l.split()] for l in out.split("\n") if l.strip()]
rep = {}
for a in range(-2 * n, 2 * n + 1):
    rep.setdefault(exp[a % N], "x^%d" % a)
for a in range(-2 * n, 2 * n + 1):
    for b in range(1, 2 * n):
        e = exp[b % N] ^ 1
        if e == 0: continue
        rep.setdefault(exp[(a + log[e]) % N], "x^%d (1+x^%d)" % (a, b))
        rep.setdefault(exp[(a - log[e]) % N], "x^%d / (1+x^%d)" % (a, b))
sel = [r for r in rows if r[0] > 1 and Fraction(r[1], 4**n) >= T]
sel.sort(key=lambda r: -r[1])
print("n=%d basis=%s: %d t with R >= %g" % (n, bname, len(sel), T))
for r in sel:
    t = r[0]
    print("  log t = %6d  R = %8.3f  LB = %7.3f  units %2d  w2 %2d  minw %d   %s" % (log[t], r[1] / 4**n, r[2] / 4**n, r[3], r[5], r[6], rep.get(t, "?") if bname == "polynomial" else ""))
