"""Writes the explicit instances referred to in DONE.md into ../artifacts/ and re-checks them.
  E_D_n3.json      : gate list E_D (n=3, D = point test at w=5), 9 inputs
  quad_n3.json     : 5 quadric gates on 9 inputs, zero set exactly G, closure_3 and centralizer both fail
  quad_n6.json     : 13 quadric gates on 18 inputs, zero set exactly G, closure_4 gains nothing
"""
import json, os, functools
import f2, recover, embed, tsys
import closure as cl
from xlfast import Closure, W_from_U, gens_sets
from cent_check import polar_from_set

out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "artifacts")
os.makedirs(out, exist_ok=True)

# --- E_D, n = 3
n = 3
F = embed.Field(n)
wstar = 5
gl, o = embed.build_E(F, embed.point_D(wstar))
tt = gl.truth_tables(o)
A = embed.shear_matrix(F, wstar)
assert all(((tt >> u) & 1) == recover.in_graph(f2.matvec(A, u), n) for u in range(1 << (3 * n)))
json.dump({"n": n, "inputs": 3 * n, "input_order": "x0..x2,y0..y2,z0..z2 = wires 0..8",
           "field_modulus_bits": bin(F.m), "w": wstar, "output_wire": o,
           "gates": [[op, a, b] for op, a, b in gl.gates],
           "note": "gate k defines wire 9+k; NOT uses its first argument; accept set = {z = x∘y + x*w in GF(8)}"},
          open(os.path.join(out, "E_D_n3.json"), "w"))
print("E_D_n3: gates", len(gl.gates), "checked against C_A exhaustively")


def mono_str(m, n):
    names = [f"x{i}" for i in range(n)] + [f"y{i}" for i in range(n)] + [f"z{i}" for i in range(n)]
    return "*".join(names[i] for i in range(3 * n) if (m >> i) & 1) or "1"


def zero_set_ok(W, n):
    N = 3 * n
    mask = (1 << n) - 1
    cnt = 0
    for u in range(1 << N):
        z = all(sum(1 for m in w if m & u == m) % 2 == 0 for w in W)
        g = ((u >> (2 * n)) & mask) == ((u & mask) & ((u >> n) & mask))
        if z != g:
            return False
        cnt += z
    return cnt == 1 << (2 * n)

# --- quadric gates n = 3 (block coordinates 0o140,0o410,0o501,0o604,0o702 over (q, xz+z, yz+z))
n = 3
G = gens_sets(n)
key = [0o140, 0o410, 0o501, 0o604, 0o702]
W = []
for v in key:
    s = set()
    for k in range(9):
        if (v >> k) & 1:
            s ^= G[k]
    W.append(s)
assert zero_set_ok(W, n)
d3 = Closure(n, 3).run(W, 9)[0]
d4 = Closure(n, 4).run(W, 9)[0]
cdim = len(recover.centralizer([polar_from_set(w, 9) for w in W], 9))
print("quad_n3: closure_3 dim", d3, "closure_4 dim", d4, "centralizer dim", cdim)
assert d3 == 5 and d4 == 9 and cdim != n
json.dump({"n": n, "gates_vanish_iff_accept": [" + ".join(sorted(mono_str(m, n) for m in w)) for w in W],
           "closure_3_dim": d3, "closure_4_dim": d4, "centralizer_dim": cdim,
           "note": "accept iff all five polynomials are 0; accept set is exactly {z_i = x_i y_i}; compose with any invertible A"},
          open(os.path.join(out, "quad_n3.json"), "w"), indent=1)

# --- quadric gates n = 6
n = 6
U = [[0, 0, 4, 3, 7, 6], [1, 2, 6, 3, 1, 4], [6, 2, 0, 7, 1, 1], [7, 1, 2, 5, 5, 0], [6, 6, 2, 6, 4, 0]]
assert tsys.is_valid(U, n, len(U))
W = W_from_U(U, n)
d4 = Closure(n, 4).run(W, 18)[0]
d5 = Closure(n, 5).run(W, 18)[0]
cdim = len(recover.centralizer([polar_from_set(w, 18) for w in W], 18))
print("quad_n6: gates", len(W), "closure_4 dim", d4, "closure_5 dim", d5, "centralizer dim", cdim)
assert zero_set_ok(W, n)
print("quad_n6: zero set checked exhaustively (2^18 points)")
json.dump({"n": n, "gates_vanish_iff_accept": [" + ".join(sorted(mono_str(m, n) for m in w)) for w in W],
           "closure_4_dim": d4, "closure_5_dim": d5, "centralizer_dim": cdim},
          open(os.path.join(out, "quad_n6.json"), "w"), indent=1)
