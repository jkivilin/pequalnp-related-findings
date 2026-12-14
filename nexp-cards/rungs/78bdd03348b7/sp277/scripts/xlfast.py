"""Degree-D closure with compressed monomial indexing (monomials of degree <= D only).
closure(W, n, D): W = list of quadrics as dict-free ints over the index of deg<=2 monomials is
avoided; polynomials are Python sets of monomial masks on input, ints over the degree-ordered index
internally (high degree = low bit, so echelon pivots eliminate high degree first)."""
import itertools, sys, time, random
import f2
import tsys


def monomials(N, D):
    out = []
    for d in range(D, -1, -1):  # high degree first -> low bit positions
        for c in itertools.combinations(range(N), d):
            out.append(sum(1 << i for i in c))
    return out


class Closure:
    def __init__(self, n, D, mult_filter=None):
        self.n, self.N, self.D = n, 3 * n, D
        self.mons = monomials(self.N, D)
        self.index = {m: k for k, m in enumerate(self.mons)}
        self.nhigh = sum(1 for m in self.mons if bin(m).count("1") > 2)
        self.mults = [m for m in self.mons if bin(m).count("1") <= D - 2]
        if mult_filter:
            self.mults = [m for m in self.mults if mult_filter(m)]

    def pack(self, monos):
        v = 0
        for m in monos:
            v ^= 1 << self.index[m]
        return v

    def unpack(self, v):
        out = []
        while v:
            low = v & -v
            out.append(self.mons[low.bit_length() - 1])
            v ^= low
        return out

    def run(self, Wsets, target, verbose=False):
        """Wsets: list of sets of monomial masks (quadrics). Returns (dimension reached, rounds)."""
        W = [frozenset(w) for w in Wsets]
        dim = len(f2.rank_basis([self.pack(w) for w in W]))
        rounds = 0
        while True:
            rounds += 1
            piv = {}
            lowmask_start = self.nhigh
            for g in W:
                for m in self.mults:
                    acc = {}
                    for t in g:
                        k = m | t
                        acc[k] = acc.get(k, 0) ^ 1
                    r = 0
                    for k, c in acc.items():
                        if c:
                            r ^= 1 << self.index[k]
                    while r:
                        p = r & -r
                        b = piv.get(p)
                        if b is None:
                            piv[p] = r
                            break
                        r ^= b
            quad = [r for p, r in piv.items() if p.bit_length() - 1 >= lowmask_start]
            newdim = len(quad)
            if verbose:
                print(f"  round {rounds}: dim {newdim}", flush=True)
            if newdim == dim or newdim >= target:
                return newdim, rounds
            dim = newdim
            W = [frozenset(self.unpack(r)) for r in quad]


def gens_sets(n):
    """Per block the three generators q, xz+z, yz+z as sets of monomial masks."""
    out = []
    for i in range(n):
        x, y, z = 1 << i, 1 << (n + i), 1 << (2 * n + i)
        out += [{z, x | y}, {x | z, z}, {y | z, z}]
    return out


def W_from_U(U, n):
    B = [0b111, 0b101, 0b011]
    d = len(U)
    eqs = [sum(U[k][i] << (3 * i) for i in range(n)) for k in range(d)]
    cs = f2.nullspace(eqs, 3 * n)
    G = gens_sets(n)
    out = []
    for c in cs:
        v = 0
        for i in range(n):
            for a in range(3):
                if (c >> (3 * i + a)) & 1:
                    v ^= B[a] << (3 * i)
        s = set()
        for k in range(3 * n):
            if (v >> k) & 1:
                s ^= G[k]
        out.append(s)
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]); d = int(sys.argv[2]); want = int(sys.argv[3]); seed = int(sys.argv[4])
    Dmax = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    rng = random.Random(seed)
    found = 0
    cls = {D: Closure(n, D) for D in range(3, Dmax + 1)}
    while found < want:
        U = [[rng.randrange(8) for _ in range(n)] for _ in range(d)]
        if not tsys.is_valid(U, n, d):
            continue
        left = tsys.linearize(U, n, d)
        if not left:
            continue
        found += 1
        W = W_from_U(U, n)
        res = []
        for D in range(3, Dmax + 1):
            t0 = time.time()
            dim, rounds = cls[D].run(W, 3 * n)
            res.append((D, dim, rounds, round(time.time() - t0)))
            if dim == 3 * n:
                break
        print(f"n={n} d={d} t-model left {left}; dimW={len(W)}; (D, closure dim, rounds, s): {res}  U={U}", flush=True)
