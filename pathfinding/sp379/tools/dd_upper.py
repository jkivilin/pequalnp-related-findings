"""Constructive upper bounds from decision diagrams (with complement sharing), over sampled variable orders.

A diagram node that depends on at least two variables becomes one gate of fan-in 3 computing
"if x then hi else lo" (negations and constants of hi, lo are absorbed into the gate), or over the full
binary basis three gates (x and hi', not-x and lo', or), one gate if hi or lo is constant or a literal of
x-free single variable is NOT assumed: only constants give the 1-gate case. So for a function with D such
nodes (D1 of them with a constant child): fan-in 3 size <= D, B2 size <= 3 D - 2 D1.
Usage: dd_upper.py OUT.json ORDERS  (functions: MCSP_3[s] for all s, parity8, the same random control as b1.py)
Self-contained except for lut.py (inner sizes).
"""
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lut  # noqa: E402

N = 8


def count(table, order):
    """(D, D1) for the diagram that tests order[0] first. Subfunctions are tuples of bits, canonical up to complement."""
    def canon(bits):
        return bits if bits[0] == 0 else tuple(1 - b for b in bits)

    def nvars(bits):                                 # number of variables a subfunction depends on (0, 1 or 2 = "2+")
        n, size, dep = len(bits), 1, 0
        while size < n:
            if any(bits[i] != bits[i ^ size] for i in range(n)):
                dep += 1
                if dep == 2:
                    return 2
            size <<= 1
        return dep

    # table re-indexed so that order[0] is the most significant bit
    bits = []
    for idx in range(1 << N):
        r = 0
        for pos, v in enumerate(order):
            if idx >> (N - 1 - pos) & 1:
                r |= 1 << v
        bits.append(table >> r & 1)
    level = {canon(tuple(bits))}
    D = D1 = 0
    while level:
        nxt = set()
        for f in level:
            if len(f) == 1 or nvars(f) < 2:
                continue
            h = len(f) // 2
            lo, hi = f[:h], f[h:]
            if lo == hi:                             # does not depend on the tested variable
                nxt.add(canon(lo))
                continue
            D += 1
            if len(set(lo)) == 1 or len(set(hi)) == 1:
                D1 += 1
            nxt.add(canon(lo))
            nxt.add(canon(hi))
        level = nxt
    return D, D1


def main():
    out, orders = sys.argv[1], int(sys.argv[2])
    inner = {f: lut.synth(f, 3, 2, None, 600, 10)["size"] for f in range(256)}
    funcs = {f"MCSP3[{s}]": sum(1 << f for f in range(256) if inner[f] <= s) for s in range(max(inner.values()))}
    mid = sorted(funcs, key=lambda k: abs(bin(funcs[k]).count("1") - 128))[0]
    rng = random.Random(379)
    ones = set(rng.sample(range(256), bin(funcs[mid]).count("1")))
    funcs["parity8"] = sum(1 << r for r in range(256) if bin(r).count("1") & 1)
    funcs[f"random8(weight of {mid})"] = sum(1 << r for r in ones)
    rng2 = random.Random(1)
    res = {}
    for name, t in funcs.items():
        best3 = best2 = None
        for i in range(orders):
            order = list(range(N))
            if i:
                rng2.shuffle(order)
            D, D1 = count(t, order)
            b2 = 3 * D - 2 * D1
            if best3 is None or D < best3[0]:
                best3 = (D, order[:])
            if best2 is None or b2 < best2[0]:
                best2 = (b2, order[:])
        res[name] = {"fanin3_upper": best3[0], "fanin3_order": best3[1], "B2_upper": best2[0],
                     "B2_order": best2[1], "orders": orders, "table": hex(t)}
        print(name, res[name], flush=True)
    json.dump(res, open(out, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
