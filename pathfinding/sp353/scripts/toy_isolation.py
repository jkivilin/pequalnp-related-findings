"""Toy for D5 (side project 353).

Toy description system on {0,1}^n, n = 12: a set A (its decider fixed and not counted), a seed =
a k x n matrix M over GF(2) (random and free, like the random string of pnK), and a description =
the k-bit value v. For seed M, v describes x iff x is the only member of A with M x = v
(guess-and-check, Theorem 4 of Hu-Lu-Oliveira; Lean: language_compression_linear).
Toy complexity of x in A:  tk(x) = least k with Pr_M[M isolates x in A] >= 2/3.
Computed exactly: integer counts over all k-row matrices, by a dynamic program over rows whose
states are the sets {d in D : R d = 0}, D = {y xor x : y in A, y != x}.
Check: the union bound (Lean) guarantees Pr >= 3/4 at k = ceil(log2 |A|) + 2 for every x in A.
No time bounds anywhere: a toy for the counting core only.

Sets (rule fixed before this version was run; the first version used larger sets, |A| = 44..66,
and was stopped for running time after one set): for seeds 1..4, the 3-CNF on 12 variables from
the fixed LCG below with the least clause count m >= 30 such that 8 <= |A| <= 32; plus the strings
of weight 2 supported on the first 8 coordinates (|A| = 28).
"""
import math
import sys
from collections import defaultdict
from fractions import Fraction

N = 12


def lcg(seed):
    while True:
        seed = (1103515245 * seed + 12345) % (1 << 31)
        yield seed >> 8


def cnf(seed, m):
    g = lcg(seed)
    clauses = []
    for _ in range(m):
        vs = []
        while len(vs) < 3:
            v = next(g) % N
            if v not in vs:
                vs.append(v)
        clauses.append([(v, next(g) % 2 == 1) for v in sorted(vs)])
    return clauses


def sat(x, clauses):
    return all(any(((x >> v) & 1) == int(pos) for v, pos in cl) for cl in clauses)


def parity(z):
    return bin(z).count("1") & 1


def coords(vecs):
    """Basis of span(vecs) by elimination; returns rank and each vector's coordinate bitmask."""
    basis = []  # list of (pivot_bit, reduced vector, coordinate mask in terms of chosen basis)
    chosen = []
    out = []
    for v in vecs:
        w, c = v, 0
        for pb, bv, bc in basis:
            if (w >> pb) & 1:
                w ^= bv
                c ^= bc
        if w:
            idx = len(chosen)
            chosen.append(v)
            pb = w.bit_length() - 1
            basis.append((pb, w, c ^ (1 << idx)))
            # v = w xor (combination c of earlier chosen); w is the new element, coordinate bit idx
            out.append(1 << idx)
        else:
            out.append(c)
    return len(chosen), out


def transitions(D, S, memo):
    if S in memo:
        return memo[S]
    idx = [i for i in range(len(D)) if (S >> i) & 1]
    rho, cs = coords([D[i] for i in idx])
    mult = 1 << (N - rho)
    res = defaultdict(int)
    for a in range(1 << rho):
        T = 0
        for i, c in zip(idx, cs):
            if parity(a & c) == 0:
                T |= 1 << i
        res[T] += mult
    memo[S] = list(res.items())
    return memo[S]


def isolation_counts(A, x, kmax):
    D = [y ^ x for y in A if y != x]
    memo = {}
    dist = {(1 << len(D)) - 1: 1}
    counts = [dist.get(0, 0)]
    for _ in range(kmax):
        new = defaultdict(int)
        for s, c in dist.items():
            if s == 0:
                new[0] += c << N
                continue
            for t, ct in transitions(D, s, memo):
                new[t] += c * ct
        dist = new
        counts.append(dist.get(0, 0))
    return counts


def main():
    sets = []
    for seed in range(1, 5):
        m = 30
        while True:
            cl = cnf(seed, m)
            A = [x for x in range(1 << N) if sat(x, cl)]
            if len(A) <= 32:
                break
            m += 1
        if len(A) >= 8:
            sets.append((f"3-CNF seed {seed}, {m} clauses", A))
        else:
            print(f"3-CNF seed {seed}: |A| = {len(A)} < 8 at m = {m}, skipped")
    sets.append(("weight 2 on the first 8 coordinates",
                 [x for x in range(1 << 8) if bin(x).count("1") == 2]))
    for name, A in sets:
        a = len(A)
        lg = math.log2(a)
        kguar = math.ceil(lg) + 2
        kmax = kguar
        hist = defaultdict(int)
        worst = Fraction(1)
        for x in A:
            counts = isolation_counts(A, x, kmax)
            probs = [Fraction(c, 1 << (N * k)) for k, c in enumerate(counts)]
            tk = next((k for k, p in enumerate(probs) if p >= Fraction(2, 3)), None)
            hist[tk] += 1
            worst = min(worst, probs[kguar])
        print(f"{name}: |A| = {a}, log2|A| = {lg:.3f}, tk histogram "
              f"{dict(sorted(hist.items(), key=lambda kv: (kv[0] is None, kv[0])))}, "
              f"min over x of Pr[isolated] at k = {kguar}: {float(worst):.4f} "
              f"(>= 3/4: {worst >= Fraction(3, 4)})")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
