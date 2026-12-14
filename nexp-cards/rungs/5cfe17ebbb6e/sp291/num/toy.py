#!/usr/bin/env python3
"""Toy model of card 4c6a93b952a3 with one palette (side project 291).

N sites on each side, H an r x N binary matrix, one colour. A blank is (X, Y) with HX = HY. The adversary
chooses for every blank an x set G(X, Y) (sites whose list is inside the palette) with rank H(G) = r and
|G| = g, and for every blank (x1, y1) a set Z of at most z tagged y sites. A pair exists iff for some blank
(X2, Y2), some a inside G(X2, Y2) with Ha != 0 and some y1 with Hy1 = H(X2 + a), the set Z(X2 + a, y1)
misses supp(y1 + Y2). Z is chosen optimally here, so the adversary wins iff for every x1 and every y1 in its
coset some z-set hits y1 + Y for all rows Y that reach x1.

The script searches for adversary x sets G by min-conflicts local search and reports whether a
pair-free assignment was found. Self-contained; run with python3 -I.
"""
import itertools, random, sys

def main():
    N, g, z, iters, seed = [int(a) for a in sys.argv[1:6]]
    rng = random.Random(seed)
    cols6 = [1, 1, 2, 2, 3, 3]
    cols8 = [1, 1, 1, 2, 2, 2, 3, 3]
    cols = {6: cols6, 8: cols8}[N]
    def syn(v):
        s = 0
        for j in range(N):
            if v >> j & 1: s ^= cols[j]
        return s
    S = [syn(v) for v in range(1 << N)]
    # options for G: subsets of size >= g with rank 2 (two distinct columns)
    opts = []
    for G in range(1 << N):
        if bin(G).count("1") != g: continue
        cs = {cols[j] for j in range(N) if G >> j & 1}
        if len(cs) >= 2: opts.append(G)
    # valid moves inside G
    subs = {}
    for G in opts:
        lst = []
        a = G
        while a:
            if S[a]: lst.append(a)
            a = (a - 1) & G
        subs[G] = lst
    blanks = [(X, Y) for X in range(1 << N) for Y in range(1 << N) if S[X] == S[Y]]
    Zsets = [sum(1 << j for j in c) for k in range(1, z + 1) for c in itertools.combinations(range(N), k)]
    Zsets = [Z for Z in Zsets if bin(Z).count("1") == z] or Zsets
    cosets = {s: [y for y in range(1 << N) if S[y] == s] for s in range(4)}
    cnt = [dict() for _ in range(1 << N)]          # cnt[x1][Y] = number of blanks in row Y reaching x1
    Gof = {}
    def add(X, Y, G, d):
        for a in subs[G]:
            c = cnt[X ^ a]
            v = c.get(Y, 0) + d
            if v: c[Y] = v
            else: del c[Y]
    def bad_y1(x1):
        """y1 in the coset of x1 that no z-set separates from the rows reaching x1."""
        rows = list(cnt[x1].keys())
        if not rows: return []
        pats = []
        for Z in Zsets:
            pats.append({Y & Z for Y in rows})
        out = []
        for y1 in cosets[S[x1]]:
            if all((y1 & Z) in p for Z, p in zip(Zsets, pats)): out.append(y1)
        return out
    for (X, Y) in blanks:
        G = rng.choice(opts); Gof[(X, Y)] = G; add(X, Y, G, 1)
    def total():
        return sum(len(bad_y1(x1)) for x1 in range(1 << N))
    cur = total()
    print(f"N={N} r=2 g={g} z={z} blanks={len(blanks)} options={len(opts)} start cost={cur}", flush=True)
    best = cur
    for it in range(iters):
        if cur == 0: break
        # pick a violated x1 and one blank that reaches it
        x1 = rng.randrange(1 << N)
        tries = 0
        while not bad_y1(x1) and tries < 200:
            x1 = rng.randrange(1 << N); tries += 1
        rows = list(cnt[x1].keys())
        if not rows: continue
        Y = rng.choice(rows)
        cand = [X for X in cosets[S[Y]] if (X ^ x1) & ~Gof[(X, Y)] == 0 and S[X ^ x1]]
        if not cand: continue
        X = rng.choice(cand)
        old = Gof[(X, Y)]
        affected = {X ^ a for a in subs[old]}
        new = rng.choice(opts)
        affected |= {X ^ a for a in subs[new]}
        before = sum(len(bad_y1(u)) for u in affected)
        rb = sum(len(cnt[u]) for u in affected)
        add(X, Y, old, -1); add(X, Y, new, 1)
        after = sum(len(bad_y1(u)) for u in affected)
        ra = sum(len(cnt[u]) for u in affected)
        # lexicographic: fewer inseparable y1 first, then fewer reaching rows
        if (after, ra) <= (before, rb) or rng.random() < 0.001:
            Gof[(X, Y)] = new; cur += after - before
        else:
            add(X, Y, new, -1); add(X, Y, old, 1)
        if cur < best:
            best = cur
        if it % 5000 == 0: print(f"  it={it} cost={cur} best={best}", flush=True)
    cur = total()
    print(f"final cost={cur} (0 means a pair-free adversary was found)")
    sizes = sorted(len(cnt[x1]) for x1 in range(1 << N))
    print("rows reaching x1: min", sizes[0], "median", sizes[len(sizes) // 2], "max", sizes[-1],
          "of", 3 * len(cosets[0]), "rows of other syndromes")
    if cur == 0:
        hist = {}
        for G in Gof.values(): hist[bin(G).count("1")] = hist.get(bin(G).count("1"), 0) + 1
        print("sizes of G used:", sorted(hist.items()))
main()
