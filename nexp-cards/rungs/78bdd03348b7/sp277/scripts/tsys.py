"""t-model of the AND-of-quadrics case. U = span(u^1..u^d) in (F_2^3)^n, block coordinates chosen so
that the possible value triples of a block are {000,100,010,001,111} (G-state and the 4 non-G points).
beta_i(t) = sum_k t_k u^k_i.  Constraints per block: b1b2 = b1b3 = b2b3.  Valid iff t = 0 is the only
solution.  Degree-2 linearization with substitution ('t-degree 2'), which is contained in the
degree-4 closure in the original variables.  Reports valid U on which it does not reach t = 0."""
import random, sys, itertools
import f2


def allowed(b):
    return b in (0, 1, 2, 4, 7)


def is_valid(U, n, d):
    # U[k][i] in 0..7 ; enumerate t via Gray code
    cur = [0] * n
    for g in range(1, 1 << d):
        k = (g & -g).bit_length() - 1
        row = U[k]
        ok = True
        for i in range(n):
            cur[i] ^= row[i]
        if all(allowed(c) for c in cur):
            return False
    return True


def linearize(U, n, d):
    """Iterated degree-2 linearization. Returns dimension of t-space left (0 = solved)."""
    # forms[i][a] = bitmask over current variables
    forms = [[sum(((U[k][i] >> a) & 1) << k for k in range(d)) for a in range(3)] for i in range(n)]
    nv = d
    while nv > 0:
        pairs = {}
        idx = 0
        for a in range(nv):
            for b in range(a + 1, nv):
                pairs[(a, b)] = idx
                idx += 1

        def prod(L1, L2):
            lin = L1 & L2  # t_k^2 = t_k
            quad = 0
            for a in range(nv):
                for b in range(a + 1, nv):
                    if (((L1 >> a) & (L2 >> b)) ^ ((L1 >> b) & (L2 >> a))) & 1:
                        quad |= 1 << pairs[(a, b)]
            return lin, quad

        eqs = []
        for i in range(n):
            p12, p13, p23 = prod(forms[i][0], forms[i][1]), prod(forms[i][0], forms[i][2]), prod(forms[i][1], forms[i][2])
            for (l1, q1), (l2, q2) in ((p12, p13), (p12, p23)):
                eqs.append(((q1 ^ q2)) | ((l1 ^ l2) << idx))  # quad part low => eliminated first
        piv = f2.rank_basis(eqs)
        lins = f2.span_basis([r >> idx for r in piv.values() if (r & ((1 << idx) - 1)) == 0])
        if not lins:
            return nv
        # substitute: new coordinates = nullspace of lins
        ker = f2.nullspace(lins, nv)  # t = sum_s s_j ker_j
        newforms = []
        for i in range(n):
            newforms.append([sum((bin(forms[i][a] & ker[j]).count("1") & 1) << j for j in range(len(ker)))
                             for a in range(3)])
        forms = newforms
        nv = len(ker)
    return 0


if __name__ == "__main__":
    n = int(sys.argv[1]); d = int(sys.argv[2]); trials = int(sys.argv[3]); seed = int(sys.argv[4])
    rng = random.Random(seed)
    valid = fails = 0
    first = None
    for _ in range(trials):
        U = [[rng.randrange(8) for _ in range(n)] for _ in range(d)]
        if not is_valid(U, n, d):
            continue
        valid += 1
        left = linearize(U, n, d)
        if left:
            fails += 1
            if first is None:
                first = (left, U)
    print(f"n={n} d={d}: valid {valid}, t-degree-2 linearization stuck {fails}", "first:", first)
