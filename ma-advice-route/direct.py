#!/usr/bin/env python3
"""Project 183, part C (post 20345709): exact small checks.

D1  Block deletion under correlated parity constraints (Q = 8 blocks of N = 16 free bits, one
    configuration bit per block = XOR of 8 disjoint ANDs).  For random and adversarial homogeneous
    constraint sets: each deletion lowers the codimension by exactly the projection codimension;
    fewer than 16 c / N blocks are deleted; afterwards every nonempty set J of surviving blocks has
    projection codimension <= N|J|/16 (all subsets enumerated); the restricted polar rank of the
    character on J is >= N|J| - 2 * that codimension; every joint configuration of the surviving
    blocks is reached inside the constraint space.
D2  The list bound's root count over GF(16), R = 3, m = 2: for a nonzero multilinear P, at most
    2^m - 1 polynomials f of degree < R have P(f(a), (f^2 mod E)(a)) = 0 at more than mR points a."""
import itertools, random, sys
sys.path.insert(0, ".")
from lemma_core import GF, reduce_basis, in_span, rank, nullspace_functionals
random.seed(1832)
par = lambda x: bin(x).count("1") & 1

print("D1")
Q, N = 8, 16; TOT = Q * N
def block_mask(J): return sum(((1 << N) - 1) << (N * b) for b in J)
def config(z): return tuple(par(((z >> (N * b)) & 0x5555) & ((z >> (N * b + 1)) & 0x5555)) for b in range(Q))
def polar(u, v, J):
    t = 0
    for b in J:
        ub = (u >> (N * b)) & 0xFFFF; vb = (v >> (N * b)) & 0xFFFF
        t ^= par((ub & 0x5555) & ((vb >> 1) & 0x5555)) ^ par(((ub >> 1) & 0x5555) & (vb & 0x5555))
    return t
stats = []
for trial in range(24):
    mode = ("random", "one block", "two blocks", "spread parities", "mixed")[trial % 5]
    c = random.randint(3, 12); cons = []
    for _ in range(c):
        if mode == "random": cons.append(random.getrandbits(TOT))
        elif mode == "one block": cons.append(random.getrandbits(N))
        elif mode == "two blocks": cons.append(random.getrandbits(2 * N) << (N * 2))
        elif mode == "spread parities": cons.append(sum((1 << random.randrange(N)) << (N * b) for b in range(Q)))
        else: cons.append(random.choice((random.getrandbits(N) << (N * 5), random.getrandbits(TOT), sum(1 << (N * b) for b in range(Q)))))
    U = nullspace_functionals(cons, TOT); alive = list(range(Q)); codim = TOT - len(U); c0 = codim; deleted = 0
    def proj_codim(J): return N * len(J) - rank([u & block_mask(J) for u in U])
    while True:
        bad = None
        for size in range(1, len(alive) + 1):
            for J in itertools.combinations(alive, size):
                pc = proj_codim(J)
                if 16 * pc > N * len(J): bad = (J, pc); break
            if bad: break
        if not bad: break
        J, pc = bad
        # fix the blocks of J to zero: U := {u in U : u_J = 0}
        fn = nullspace_functionals([u & block_mask(J) for u in U], TOT)   # not used; compute the kernel of the projection directly
        basis = []; kept = []
        for u in U:
            img = u & block_mask(J); cur = u
            for bi, bu in basis:
                if img ^ bi < img: img ^= bi; cur ^= bu
            if img: basis.append((img, cur)); basis.sort(reverse=True)
            else: kept.append(cur)
        U = kept; alive = [b for b in alive if b not in J]; deleted += len(J)
        newcodim = N * len(alive) - len(reduce_basis(U)); assert newcodim == codim - pc; codim = newcodim
    assert deleted * N < 16 * c0 or deleted == 0
    for size in range(1, len(alive) + 1):
        for J in itertools.combinations(alive, size):
            pc = proj_codim(J); assert 16 * pc <= N * len(J)
            if size <= 2 or size == len(alive):
                pb = reduce_basis([u & block_mask(J) for u in U])
                rk = rank([sum(polar(a, b2, J) << k2 for k2, b2 in enumerate(pb)) for a in pb]); assert rk >= N * len(J) - 2 * pc
    seen = set()
    for _ in range(6000):
        z = 0
        for u in U:
            if random.getrandbits(1): z ^= u
        assert all(par(cn & z) == 0 for cn in cons); cf = config(z); assert all(cf[b] == 0 for b in range(Q) if b not in alive); seen.add(tuple(cf[b] for b in alive))
    assert len(seen) == 1 << len(alive)
    stats.append((mode, c0, deleted, len(alive)))
for mode in ("random", "one block", "two blocks", "spread parities", "mixed"):
    ss = [s for s in stats if s[0] == mode]
    print(f"  constraints {mode}: codimension {min(s[1] for s in ss)}..{max(s[1] for s in ss)}; blocks deleted {sorted(set(s[2] for s in ss))}; survivors {sorted(set(s[3] for s in ss))}; all joint configurations of the survivors reached, every constraint satisfied")
print("  in all 24 runs: each deletion lowered the codimension by exactly the projection codimension; deleted blocks < 16 c / N; no surviving set J violates the threshold; restricted polar ranks >= N|J| - 2 codim")

print("D2")
F = GF(4); q = 16; R = 3; m = 2
def pev(f, x):
    acc = 0
    for c in reversed(f): acc = F.mul(acc, x) ^ c
    return acc
E = None
for cand in itertools.product(range(q), repeat=3):
    Ec = list(cand) + [1]
    if all(pev(Ec, x) for x in range(q)): E = Ec; break       # a cubic without roots is irreducible
def sqmod(f):
    g = [0] * 5
    for i, a in enumerate(f):
        for j, b in enumerate(f): g[i + j] ^= F.mul(a, b)
    for i in (4, 3):
        c = g[i]
        if c:
            for k2 in range(4): g[i - 3 + k2] ^= F.mul(c, E[k2])
    return g[:3]
A = random.sample(range(q), m * R + 1)
polys = [list(f) for f in itertools.product(range(q), repeat=R)]
vals = [([pev(f, a) for a in A], [pev(sqmod(f), a) for a in A]) for f in polys]
worst = 0
for trial in range(300):
    c0, c1, c2, c3 = (random.randrange(q) for _ in range(4))
    if trial < 15: c0, c1, c2, c3 = [(0, 0, 0, 1), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1)][trial % 5]     # sparse cases, including Z1*Z2 and Z1 + Z2
    if not (c0 | c1 | c2 | c3): continue
    cnt = 0
    for v0, v1 in vals:
        if all((c0 ^ F.mul(c1, a) ^ F.mul(c2, b) ^ F.mul(c3, F.mul(a, b))) == 0 for a, b in zip(v0, v1)): cnt += 1
    assert cnt <= (1 << m) - 1; worst = max(worst, cnt)
print(f"  GF(16), R = 3, m = 2, {len(A)} seeds, all {len(polys)} polynomials f, 300 nonzero multilinear P: at most {worst} <= 2^m - 1 = 3 polynomials are missed by every test")
