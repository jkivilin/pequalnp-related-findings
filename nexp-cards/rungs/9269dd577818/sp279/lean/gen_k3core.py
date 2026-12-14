#!/usr/bin/env python3
"""Project 279: writes lean/K3Core.lean. Each characteristic-2 step is a linear combination of hypotheses plus a
multiple of 2 = 0; the multiple is computed here with sympy (python3 -I gen_k3core.py)."""
import sympy as sp
th, b, bp, e, ep, c, v, w, a, bb, d, be0, de = sp.symbols("θ b b' e e' c v w a b d β δ")
names = {th: "θ", b: "b", bp: "b'", e: "e", ep: "e'", c: "c", v: "v", w: "w", a: "a", d: "d", be0: "β", de: "δ"}
def lean(expr):
    s = sp.sstr(sp.expand(expr)).replace("**", " ^ ")
    return s
def two(T, comb):
    """T and comb are sympy expressions (lhs - rhs forms); returns the Lean coefficient of h2c."""
    res = sp.expand(T - comb)
    half = sp.expand(res / 2)
    assert all(co.is_integer for co in sp.Poly(half, *sorted(half.free_symbols, key=str)).coeffs()) if half != 0 else True, (T, comb, half)
    return "(" + lean(half) + ")"
s = bp**2 + bp; r = ep**2 + ep; Db = b + bp; De = e + ep
h1 = b**2 + b - th*s; h2 = e**2 + e - th*r; h3 = b*e*(b+e) - th*(bp*ep*(bp+ep))
E = s*De + r*Db; E1 = Db**2 + Db - (th+1)*s; E2 = De**2 + De - (th+1)*r
k = {}
k["E0"] = two(th*E, h3 - e*h1 - b*h2)
k["E1"] = two(E1, h1)
k["E2"] = two(E2, h2)
k["hDe"] = two(s*De - r*Db, E)
A1 = (r*Db)**2 + s*(r*Db) - (th+1)*r*s**2
k["key"] = two(r*(r+s)*Db**2, A1 - r*s*E1)
k["fin"] = two((ep+bp)*(ep+bp+1), r + s)
# trace_core, with a, b (here bb), d elements of F:  aeq: c (v^2+v) = a, beq: c (w^2+w) = b, deq: c (v^2 w + v w^2) = d
Ra = c*(v**2+v) - a; Rb = c*(w**2+w) - bb; Rd = c*(v**2*w + v*w**2) - d
RI = a*w - d - bb*v
k["I"] = two(RI, w*Ra + v*Rb - Rd)
TII = c*v*(bb*(a+bb)) - a*(bb*(a+bb)) - c*(d*(d+a))
k["II"] = two(TII, -a**2*Rb + c*RI*(a*w + d + bb*v + a) + bb**2*Ra)
RII = c*v*be0 - a*be0 - c*de
X = c*be0*v; Y = a*be0 + c*de
TIII = c**2*(de*(de+be0)) - a**2*be0**2
k["III"] = two(TIII, c*be0**2*Ra - RII*(X + Y + c*be0))
k["dep"] = two(c*((w+v)*(w+v+1)), Rb - Ra + (a - bb))      # with a = b: Rb - Ra + (a - b)
src = open("/home/jussi/sources/pequalnp/side-project279_workdir/lean/K3Core.lean.in").read()
for key, val in k.items(): src = src.replace("@@%s@@" % key, val)
assert "@@" not in src, [l for l in src.split("\n") if "@@" in l]
open("/home/jussi/sources/pequalnp/side-project279_workdir/lean/K3Core.lean", "w").write(src)
print("written", len(src))
