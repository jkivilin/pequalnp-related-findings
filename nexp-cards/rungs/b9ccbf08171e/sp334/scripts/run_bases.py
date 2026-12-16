#!/usr/bin/env python3
"""dim V(u) for structured bases (plan steps S2/S3).
Usage: python3 -I run_bases.py N [--lemma] [--reps R]
Families (each with R random choices of generators / multipliers):
  prodP  : product of polynomial bases of subfields with pairwise coprime degrees (all orderings
           of the factorisation of N into coprime parts with >= 2 parts)
  prodN  : same with normal bases of the factors
  lines  : union of subfield lines s_t * E_t (E_t subfields of index >= 3, basis of E_t inside,
           s_t random), filled greedily to a basis of K; several degree mixes
  rand   : random basis
Without --lemma the run uses no lemma (local per-pair elimination + global elimination only).
"""
import sys, os, random, time
from itertools import combinations, permutations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, rank  # noqa
from solver import solve, check_H  # noqa
from math import gcd


def coprime_factorisations(n):
    # unordered factorisations n = a_1 * ... * a_k, k >= 2, a_i > 1 pairwise coprime
    pp = []
    m, d = n, 2
    while d * d <= m:
        if m % d == 0:
            q = 1
            while m % d == 0:
                m //= d
                q *= d
            pp.append(q)
        d += 1
    if m > 1:
        pp.append(m)
    res = set()

    def part(items, blocks):
        if not items:
            if len(blocks) >= 2:
                prods = tuple(sorted(eval('*'.join(map(str, b))) for b in blocks))
                res.add(prods)
            return
        x, rest = items[0], items[1:]
        for b in blocks:
            b.append(x)
            part(rest, blocks)
            b.pop()
        blocks.append([x])
        part(rest, blocks)
        blocks.pop()
    part(pp, [])
    return sorted(res)


def product_basis(F, degs, kind='poly'):
    out = [1]
    for d in degs:
        b = F.subfield_basis(d, kind)
        out = [F.mul(x, y) for x in out for y in b]
    return out


def lines_basis(F, degs, rng):
    """greedy union of lines s * E (E of degree d from degs, cycling), s random"""
    n = F.n
    u = []
    t = 0
    tries = 0
    while len(u) < n and tries < 1000:
        tries += 1
        d = degs[t % len(degs)]
        t += 1
        s = rng.getrandbits(n) or 1
        cand = [F.mul(s, b) for b in F.subfield_basis(d)]
        rng.shuffle(cand)
        for c in cand:
            if len(u) < n and rank(u + [c]) == len(u) + 1:
                u.append(c)
    assert len(u) == n
    return u


def main():
    n = int(sys.argv[1])
    lemma = '--lemma' in sys.argv
    reps = 2
    if '--reps' in sys.argv:
        reps = int(sys.argv[sys.argv.index('--reps') + 1])
    F = GF(n)
    rng = random.Random(334 + n)
    print(f"# n={n} modulus=0x{F.f:x} lemma={lemma} reps={reps}", flush=True)
    divs = [d for d in range(2, n) if n % d == 0 and n // d >= 3]
    runs = []
    for fac in coprime_factorisations(n):
        for perm in sorted(set(permutations(fac))):
            runs.append((f"prodP{perm}", lambda perm=perm: product_basis(F, perm, 'poly')))
            runs.append((f"prodN{perm}", lambda perm=perm: product_basis(F, perm, 'normal')))
    mixes = [[d] for d in divs] + [list(c) for c in combinations(divs, 2)]
    if len(mixes) > 12:
        mixes = mixes[:6] + rng.sample(mixes[6:], 6)
    for mix in mixes:
        for r in range(reps):
            runs.append((f"lines{mix}#{r}", lambda mix=mix: lines_basis(F, mix, rng)))
    for r in range(reps):
        runs.append((f"rand#{r}", lambda: [rng.getrandbits(n) for _ in range(n)]))
    total_nonzero = 0
    for name, mk in runs:
        u = mk()
        if rank(u) != n:
            print(f"{name}: not a basis, skipped", flush=True)
            continue
        t0 = time.time()
        dim, basis, st = solve(F, u, local=not lemma, lemma=lemma)
        extra = ''
        if dim:
            total_nonzero += 1
            bad = sum(check_H(F, u, T, list(combinations(range(n), 2)), trials=2) for T in basis[:3])
            extra = f" direct-check-bad={bad}"
        print(f"{name}: dim V = {dim} {st} {time.time() - t0:.1f}s{extra}", flush=True)
    print(f"# bases with nonzero V: {total_nonzero} of {len(runs)}")


if __name__ == '__main__':
    main()
