# Side project 243: rectangle checks.
# (a) post 20353607: exact counts of opposite-ball rectangles for the dependent pair
#     x_{2i-1}+x_{2i}+y_i = 0 (i <= h/2), all syndrome weights and all radii with a_j+b_j <= h-d-1;
#     checks min(|I|,|J|) <= sqrt(|I||J|) <= D * 2^{-2h(1-H(theta))} (1-p^6)^{h/4}.
# (b) post 20353622: brute force of a scaled-down instance of the type construction:
#     min over cross pairs of x- and y-distance equals the sum of per-group weight/parity bounds.
import itertools, math, sys
from fractions import Fraction as Fr
FAIL = []
def check(name, c):
    if not c:
        FAIL.append(name); print("FAIL", name, flush=True)

def polymul(A, B):
    R = {}
    for (i, j), u in A.items():
        for (k, l), v in B.items():
            R[(i + k, j + l)] = R.get((i + k, j + l), 0) + u * v
    return R
def polypow(A, e):
    R = {(0, 0): 1}
    for _ in range(e):
        R = polymul(R, A)
    return R
S0 = {(0, 0): 1, (1, 1): 2, (2, 0): 1}     # syndrome 0: 000, 011, 101, 110 (x-weight, y-weight)
S1 = {(0, 1): 1, (1, 0): 2, (2, 1): 1}     # syndrome 1
def H2(x): return 0.0 if x in (0, 1) else -(x * math.log2(x) + (1 - x) * math.log2(1 - x))

print("== (a) 20353607 exact counts ==")
for p in (Fr(1, 4), Fr(1, 8), Fr(3, 8), Fr(1, 10)):
    for h in range(4, 33, 2):
        d = math.floor(p * h); theta = (1 - p) / 2
        free = polypow({(0, 0): 1, (0, 1): 1}, h // 2)
        cnt = {}
        for w in range(h // 2 + 1):
            G = polymul(polymul(polypow(S1, w), polypow(S0, h // 2 - w)), free)
            # cumulative counts C[a1][a2] = #{x-weight <= a1, y-weight <= a2}
            C = [[0] * (h + 1) for _ in range(h + 1)]
            for (i, j), v in G.items():
                C[i][j] += v
            for i in range(h + 1):
                for j in range(h + 1):
                    C[i][j] += (C[i - 1][j] if i else 0) + (C[i][j - 1] if j else 0) - (C[i - 1][j - 1] if i and j else 0)
            cnt[w] = C
        D = 2 ** (3 * h // 2)
        bound = D * 2 ** (-2 * h * (1 - H2(float(theta)))) * (1 - float(p) ** 6) ** (h / 4)
        worst = 0.0; ok_exact = True
        R = h - d - 1
        for w in range(h // 2 + 1):
            for a1 in range(0, R + 1):
                for a2 in range(0, R + 1):
                    I = cnt[w][min(a1, h)][min(a2, h)]
                    J = cnt[h // 2 - w][R - a1][R - a2]
                    # exact intermediate: |I||J| <= P[z]P[zbar] / ((1-th)^{4h} (th/(1-th))^{a1+a2+b1+b2})
                    Pz = ((1 + p ** 3) / 2) ** (h // 2 - w) * ((1 - p ** 3) / 2) ** w
                    Pzb = ((1 + p ** 3) / 2) ** w * ((1 - p ** 3) / 2) ** (h // 2 - w)
                    rhs = Pz * Pzb / ((1 - theta) ** (4 * h) * (theta / (1 - theta)) ** (2 * R))
                    if I * J > rhs:
                        ok_exact = False
                    worst = max(worst, math.sqrt(I * J) / bound)
        check("20353607 exact intermediate p=%s h=%d" % (p, h), ok_exact)
        check("20353607 final bound p=%s h=%d (worst ratio %.4f)" % (p, h, worst), worst <= 1 + 1e-12)
        if h in (8, 16, 24, 32):
            print("p=%s h=%2d d=%2d: max sqrt(|I||J|)/bound = %.4f" % (p, h, d, worst), flush=True)

print("== (b) 20353622 scaled-down brute force ==")
# groups: G1 = n1 triples with prescribed parity counts (inputs free), G2/G3 = 2-bit input types,
# free bits with prescribed weights. Strings enumerated exhaustively.
def strings_g1(n1, k):  # n1 triples, k parity-ones, any inputs
    out = []
    for par in itertools.combinations(range(n1), k):
        for choice in itertools.product((0, 1), repeat=n1):
            xs, ys = [], []
            for i in range(n1):
                pa = 1 if i in par else 0
                u = choice[i]; v = u ^ pa
                xs += [u, v]; ys.append(pa)
            out.append((tuple(xs), tuple(ys)))
    return out
def strings_typed(counts):  # counts of symbols 00,01,10,11
    syms = [(0, 0), (0, 1), (1, 0), (1, 1)]
    seq = [s for s, c in zip(syms, counts) for _ in range(c)]
    out = set()
    for perm in set(itertools.permutations(seq)):
        xs = tuple(b for s in perm for b in s); ys = tuple(s[0] ^ s[1] for s in perm)
        out.add((xs, ys))
    return list(out)
def strings_free(n, k):
    return [((), tuple(1 if i in c else 0 for i in range(n))) for c in itertools.combinations(range(n), k)]
def mind(Rs, Cs):
    mx = min(sum(a != b for a, b in zip(r[0], c[0])) for r in Rs for c in Cs)
    my = min(sum(a != b for a, b in zip(r[1], c[1])) for r in Rs for c in Cs)
    return mx, my
inst = [  # (n1, k_row, k_col, A counts, B counts, nfree, f_row, f_col)
    (4, 1, 3, (2, 1, 1, 0), (1, 1, 1, 1), 4, 1, 3),
    (3, 0, 2, (1, 1, 1, 1), (2, 1, 0, 1), 3, 1, 2),
    (4, 1, 2, (3, 0, 1, 0), (1, 2, 1, 0), 2, 0, 2),
]
bar = lambda c: (c[3], c[2], c[1], c[0])
for (n1, kr, kc, Ac, Bc, nf, fr, fc) in inst:
    groups_r = [strings_g1(n1, kr), strings_typed(Ac), strings_typed(Bc), strings_free(nf, fr)]
    groups_c = [strings_g1(n1, kc), strings_typed(bar(Bc)), strings_typed(bar(Ac)), strings_free(nf, fc)]
    per = [mind(R, C) for R, C in zip(groups_r, groups_c)]
    wt = lambda c: c[1] + c[2] + 2 * c[3]
    pr = lambda c: c[1] + c[2]
    pred_x = abs(kc - kr) + abs(wt(bar(Bc)) - wt(Ac)) + abs(wt(bar(Ac)) - wt(Bc))
    pred_y = abs(kc - kr) + abs(pr(bar(Bc)) - pr(Ac)) + abs(pr(bar(Ac)) - pr(Bc)) + abs(fc - fr)
    # full product sets (min over product = sum of group mins); brute-force the full product on the smallest
    tot = (sum(p[0] for p in per), sum(p[1] for p in per))
    print("instance", (n1, kr, kc, Ac, Bc, nf, fr, fc), "group mins", per, "sum", tot, "bounds", (pred_x, pred_y))
    check("20353622 lower bounds hold", tot[0] >= pred_x and tot[1] >= pred_y)
    check("20353622 lower bounds attained (monotone coupling)", tot == (pred_x, pred_y))
# full-product brute force on a tiny instance to confirm additivity
R = [tuple(a + b for a, b in zip(r1, r2)) for r1 in strings_g1(2, 0) for r2 in strings_typed((1, 1, 0, 0))]
R = [((r1[0] + r2[0]), (r1[1] + r2[1])) for r1 in strings_g1(2, 0) for r2 in strings_typed((1, 1, 0, 0))]
C = [((c1[0] + c2[0]), (c1[1] + c2[1])) for c1 in strings_g1(2, 2) for c2 in strings_typed(bar((1, 0, 1, 0)))]
full = mind(R, C)
sep = tuple(map(sum, zip(mind(strings_g1(2, 0), strings_g1(2, 2)), mind(strings_typed((1, 1, 0, 0)), strings_typed(bar((1, 0, 1, 0)))))))
print("tiny full-product min", full, "sum of group mins", sep)
check("additivity on product sets", full == sep)
print("ALL PASS" if not FAIL else "FAILURES: %d" % len(FAIL))
sys.exit(0 if not FAIL else 1)
