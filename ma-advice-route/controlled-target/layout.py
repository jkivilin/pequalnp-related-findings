#!/usr/bin/env python3
"""Exact small-model checks for project 143 (separate overlap conditions for controls and data).

Model: q = 4, r = 2, so 16 outputs labelled a = (a_0, a_1) in GF(4)^2.  Field of control words
GF(4) (2r <= 4 < 4r), pi = low bit.  k blocks.  Controls: for each column j and each digit
value v an array of k words.  Data: per block an L x q bit array, L = 3; output a reads the
entries (l, a_0 + a_1 * x_l) at three distinct points x_l.
   G_a = XOR over blocks i of Maj_3(data of a in block i) * pi(u_(i,0) * u_(i,1)).
S1.  Layout: two distinct outputs differ in a digit, so the second never reads the first's
     array in that column; and they share at most r - 1 = 1 data position per block.
S2.  Hybrid for a challenged output a: with everything outside a's seed frozen at random,
     every other output is, as a function of a's seed, independent of one of a's control
     columns, and for fixed controls it has binary degree <= r - 1 = 1 in a's data.
S3.  Box step: for random ternary characters prod_(a') w^(e_a' G_a') over the other outputs,
     the 2^r-corner product over a's control columns does not depend on a's data, for every
     pair of control settings; and the corner sum of a random degree-2 binary polynomial of
     the other outputs has degree <= 2 (r - 1) = 2 in a's data."""
import itertools, random
MUL4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
q, r, L = 4, 2, 3
XS = [1, 2, 3]
labels = list(itertools.product(range(q), repeat=r))
def graph(a): return [(l, a[0] ^ MUL4[a[1]][XS[l]]) for l in range(L)]

print("S1")
for a in labels:
    for b in labels:
        if a == b: continue
        assert any(a[j] != b[j] for j in range(r))
        assert len(set(graph(a)) & set(graph(b))) <= r - 1
print(f"  {len(labels)} outputs: every other output differs in a digit (misses that control array) and shares <= {r - 1} data position per block")

def outputs(ctrl, data, k):
    out = {}
    for a in labels:
        v = 0
        for i in range(k):
            bits = [data[i][pos] for pos in graph(a)]
            maj = 1 if sum(bits) >= 2 else 0
            en = MUL4[ctrl[(0, a[0])][i]][ctrl[(1, a[1])][i]] & 1
            v ^= maj & en
        out[a] = v
    return out

print("S2 / S3")
random.seed(1); checked = 0
for trial in range(30):
    k = random.choice((1, 2))
    a = random.choice(labels)
    ctrl = {(j, v): [random.randrange(4) for _ in range(k)] for j in range(r) for v in range(q)}
    data = [{(l, c): random.randrange(2) for l in range(L) for c in range(q)} for _ in range(k)]
    mypos = graph(a)
    def run(c, y):                         # c = (words of column 0, words of column 1), y = data bits of a
        ct = dict(ctrl); ct[(0, a[0])] = list(c[0]); ct[(1, a[1])] = list(c[1])
        dt = [dict(d) for d in data]
        for i in range(k):
            for t, pos in enumerate(mypos): dt[i][pos] = y[i * L + t]
        return outputs(ct, dt, k)
    cs = list(itertools.product(itertools.product(range(4), repeat=k), repeat=2))
    ys = list(itertools.product((0, 1), repeat=k * L))
    table = {(c, y): run(c, y) for c in cs for y in ys}
    others = [b for b in labels if b != a]
    for b in others:
        # independent of some control column
        miss = [j for j in range(r) if all(table[(c, y)][b] == table[((c[0] if j == 1 else cs[0][0], c[1] if j == 0 else cs[0][1]), y)][b]
                                           for c in cs for y in ys)]
        assert miss, "an earlier output depends on both control columns"
        # degree <= 1 in data for fixed controls: second differences vanish
        for c in random.sample(cs, min(len(cs), 6)):
            f = [table[(c, y)][b] for y in ys]; n = k * L
            for y in range(1 << n):
                for i in range(n):
                    for j in range(i + 1, n):
                        if not (y >> i) & 1 and not (y >> j) & 1:
                            idx = lambda v: sum(((v >> (n - 1 - t)) & 1) << (n - 1 - t) for t in range(n))
                            g = lambda v: f[int("".join(str((v >> t) & 1) for t in range(n)), 2)]
                            assert g(y) ^ g(y | 1 << i) ^ g(y | 1 << j) ^ g(y | 1 << i | 1 << j) == 0
    for rep in range(3):
        e = {b: random.randrange(3) for b in others}
        quad = [(random.choice(others), random.choice(others)) for _ in range(6)]
        for c0 in random.sample(cs, min(len(cs), 8)):
            for c1 in random.sample(cs, min(len(cs), 8)):
                tern = None; cornersum = []
                for y in ys:
                    et = 0; eb = 0
                    for eps in itertools.product((0, 1), repeat=r):
                        c = (c1[0] if eps[0] else c0[0], c1[1] if eps[1] else c0[1])
                        G = table[(c, y)]
                        et += (1 if sum(eps) % 2 == 0 else -1) * sum(e[b] * G[b] for b in others)
                        eb ^= sum(G[u] & G[v] for u, v in quad) & 1
                    et %= 3
                    if tern is None: tern = et
                    assert et == tern, "ternary corner product depends on the data"
                    cornersum.append(eb)
                # degree <= 2 in data: all third differences vanish
                n = k * L
                g = lambda v: cornersum[int("".join(str((v >> t) & 1) for t in range(n)), 2)]
                for i, j, m in itertools.combinations(range(n), 3):
                    for y in range(1 << n):
                        if (y >> i) & 1 or (y >> j) & 1 or (y >> m) & 1: continue
                        s = 0
                        for mask in range(8):
                            s ^= g(y | ((mask & 1) << i) | (((mask >> 1) & 1) << j) | (((mask >> 2) & 1) << m))
                        assert s == 0
                checked += 1
print(f"  30 random freezes (k = 1, 2): every other output misses a control column and has degree <= 1 in the current data; "
      f"{checked} corner products: ternary part independent of the data, binary corner sum of degree <= 2")
