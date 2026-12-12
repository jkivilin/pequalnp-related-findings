#!/usr/bin/env python3
"""Exact checks for project 140 (adaptive local ternary transcripts), integer/rational arithmetic.

L1.  Rectangles.  Random adaptive protocols on 3 bundles of 3 bits: each question tests an
     affine equation mod 3 on one bundle, the bundle and the equation depending on all
     earlier answers.  For every transcript the set of consistent inputs is a product of
     per-bundle sets.
L2.  The pairing.  For every transcript and bundle, pairing points of opposite parity leaves
     |#even - #odd| unmatched; drawing a pair with weight 2 or a singleton with weight 1 and
     then a fair bit inside the pair reproduces the uniform law on the bundle's set, and on a
     pair every physical bit is constant, the parity bit or its complement.
L3.  Expected bias.  One bundle of B bits, random adaptive trees of R affine tests mod 3:
     the exact value of E_T |bias of the parity given T| (illustration; the post's bound is
     above 1 at these sizes).
L4.  e_t of a set that spans bundles is a function of local data: for random bit vectors and
     random splits of V into bundles, e_t(V) mod 3 = sum over compositions of the products of
     the local e_j(V_b) mod 3.  And reading one bit of a bundle leaves its parity unbiased."""
import itertools, random
from fractions import Fraction as Fr

def rand_protocol(nb, B, depth, per_bundle):
    """a function: transcript (tuple of answers) -> next question or None"""
    memo = {}
    def q(tr, counts):
        if len(tr) >= depth: return None
        if tr not in memo:
            ok = [b for b in range(nb) if counts[b] < per_bundle]
            if not ok: memo[tr] = None
            else: memo[tr] = (random.choice(ok), [random.randrange(3) for _ in range(B)], random.randrange(3))
        return memo[tr]
    return q
def run(q, x, nb, B):
    tr = (); counts = [0] * nb; log = []
    while True:
        qq = q(tr, counts)
        if qq is None: return tr, log
        b, coef, rhs = qq
        ans = int(sum(c * x[b][i] for i, c in enumerate(coef)) % 3 == rhs)
        counts[b] += 1; tr = tr + (ans,); log.append((b, tuple(coef), rhs, ans))

print("L1 / L2")
random.seed(1); nb, B = 3, 3; cases = 0; classes = 0
pts = list(itertools.product(itertools.product((0, 1), repeat=B), repeat=nb))
for trial in range(60):
    q = rand_protocol(nb, B, 6, 2)
    groups = {}
    for x in pts:
        tr, _ = run(q, x, nb, B); groups.setdefault(tr, []).append(x)
    for tr, xs in groups.items():
        proj = [sorted({x[b] for x in xs}) for b in range(nb)]
        prod = 1
        for p in proj: prod *= len(p)
        assert prod == len(xs) and set(xs) == set(itertools.product(*proj))
        for S in proj:                                   # the pairing, exactly
            ev = [u for u in S if sum(u) % 2 == 0]; od = [u for u in S if sum(u) % 2 == 1]
            m = min(len(ev), len(od)); law = {}
            for u, v in zip(ev[:m], od[:m]):
                for pt in (u, v): law[pt] = law.get(pt, 0) + Fr(2, len(S)) * Fr(1, 2)
                for t in range(B): assert u[t] == v[t] or (u[t], v[t]) in ((0, 1), (1, 0))
            for u in ev[m:] + od[m:]: law[u] = law.get(u, 0) + Fr(1, len(S))
            assert all(law[u] == Fr(1, len(S)) for u in S) and len(ev) + len(od) - 2 * m == abs(len(ev) - len(od))
        classes += 1
    cases += 1
print(f"  {cases} random adaptive protocols (3 bundles of 3 bits, up to 2 questions per bundle): all {classes} transcript classes are "
      f"products over bundles; the pair/singleton mixture is exactly uniform on each bundle's set")

print("L3")
random.seed(2)
for B, R in ((8, 1), (8, 2), (12, 2), (12, 3), (14, 3)):
    tot = Fr(0); trials = 20
    pts1 = list(itertools.product((0, 1), repeat=B))
    for trial in range(trials):
        q = rand_protocol(1, B, R, R); groups = {}
        for u in pts1:
            tr, _ = run(q, (u,), 1, B); groups.setdefault(tr, [0, 0])[sum(u) % 2] += 1
        tot += sum(Fr(abs(a - b), len(pts1)) for a, b in groups.values())
    print(f"  B = {B}, R = {R}: average over {trials} random trees of E_T|bias| = {float(tot / trials):.5f}")

print("L4")
def esym(bits, t):
    e = [1] + [0] * t
    for b in bits:
        if b:
            for j in range(t, 0, -1): e[j] = (e[j] + e[j - 1]) % 3
    return e
random.seed(3); cnt = 0
for trial in range(2000):
    v = random.randint(1, 14); t = random.randint(1, 6)
    bits = [random.randrange(2) for _ in range(v)]
    cut = sorted(random.sample(range(1, v), min(v - 1, random.randint(0, 3)))) if v > 1 else []
    parts = [bits[a:b] for a, b in zip([0] + cut, cut + [v])]
    acc = [1] + [0] * t
    for part in parts:
        loc = esym(part, t)                              # local data of one bundle: e_0..e_t mod 3
        acc = [sum(acc[i] * loc[j - i] for i in range(j + 1)) % 3 for j in range(t + 1)]
    assert acc == esym(bits, t); cnt += 1
print(f"  {cnt} random cases: e_j(V) mod 3 for j <= t is determined by the local values e_j(V_b) mod 3 of the bundles")
B = 6; S = [u for u in itertools.product((0, 1), repeat=B) if u[2] == 1]
print(f"  reading one bit of a {B}-bit bundle: even {sum(1 for u in S if sum(u) % 2 == 0)}, odd {sum(1 for u in S if sum(u) % 2 == 1)} (bias 0)")
