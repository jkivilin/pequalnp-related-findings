"""Analyse an extremal class: scalars, stabiliser field, monomiality, intersection sizes.

usage: python3 -I analyze.py N e1,e2,...,eN [I as digits, default largest class first member]
"""
import sys
import os
import itertools
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, mul, inv, power, Basis, classes, support_table


def bits(x, n):
    return [i for i in range(n) if x >> i & 1]


def main():
    n = int(sys.argv[1])
    poly = IRRED[n]
    m = n // 2
    B = [int(x) for x in sys.argv[2].split(",")]
    sup = support_table(B, n, poly)
    cl = classes(B, n, poly, sup)
    cl.sort(key=len, reverse=True)
    print("class sizes", sorted((len(c) for c in cl), reverse=True))
    big = cl[0] if len(sys.argv) < 4 else next(c for c in cl if sum(1 << int(ch) for ch in sys.argv[3]) in c)
    I = big[0]
    print("class:", ["".join(map(str, bits(J, n))) for J in big])
    inter = Counter()
    for a, b in itertools.combinations(big, 2):
        inter[bin(a & b).count("1")] += 1
    print("pairwise |J n J'| multiset:", dict(sorted(inter.items())))
    # union / intersection of the class
    u, it = 0, (1 << n) - 1
    for J in big:
        u |= J
        it &= J
    print("union", bits(u, n), "intersection", bits(it, n))
    # scalars d with d V_I = V_J
    bas = Basis(B, n)
    Ivec = [B[i] for i in bits(I, n)]
    stab = []
    byJ = {}
    for d in range(1, 1 << n):
        img = [bas.coords(mul(d, v, n, poly)) for v in Ivec]
        un = 0
        for s in img:
            un |= s
        if bin(un).count("1") == m:
            byJ.setdefault(un, []).append((d, img))
            if un == I:
                stab.append(d)
    print("stabiliser of U has", len(stab) + 1, "elements (subfield F_U)")
    mono = 0
    for J, lst in byJ.items():
        d, img = lst[0]
        is_mono = any(all(bin(s).count("1") == 1 for s in im) for _, im in lst)
        mono += is_mono
        print("  J=", "".join(map(str, bits(J, n))), "scalars", len(lst), "monomial" if is_mono else "non-monomial",
              "d=", d, "images of e_I:", ["".join(map(str, bits(s, n))) for s in img])
    print("monomial patterns", mono, "of", len(byJ))


if __name__ == "__main__":
    main()
