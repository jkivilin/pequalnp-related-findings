"""Embedding of a uniquely satisfiable circuit D (n inputs) into a gate list E_D on 3n inputs
that computes C_A for the shear A(x,y,z) = (x, y, z + x*w), w the accepting input of D,
product in F_{2^n}:

    E_D(x,y,z) = [x = 0 and z = 0]  or  [x != 0 and D((z + x∘y) / x)]

Builds explicit fan-in-2 gate lists, checks them exhaustively against C_A (bit-parallel truth
tables), runs the point-based recovery of recover.py on E_D and decodes w from its output.
Gate list: inputs are wires 0..R-1; gate k is (op, a, b) defining wire R+k; ops AND, XOR, OR, NOT.
"""
import random
import sys

import f2
import recover


def find_irreducible(n):
    def mulmod(a, b, m):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if (a >> n) & 1:
                a ^= m
        return r

    for low in range(1, 1 << n, 2):
        m = (1 << n) | low
        # irreducible iff x^(2^n) = x and gcd conditions; brute force for small n: no root-free factor
        ok = True
        for d in range(1, n // 2 + 1):
            for f in range(1 << d, 1 << (d + 1)):
                # polynomial division m mod f
                r = m
                while r.bit_length() >= f.bit_length():
                    r ^= f << (r.bit_length() - f.bit_length())
                if r == 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return m
    raise ValueError


class Field:
    def __init__(self, n):
        self.n = n
        self.m = find_irreducible(n)

    def mul(self, a, b):
        r = 0
        for i in range(self.n):
            if (b >> i) & 1:
                r ^= a << i
        for k in range(2 * self.n - 2, self.n - 1, -1):
            if (r >> k) & 1:
                r ^= self.m << (k - self.n)
        return r

    def inv(self, a):
        r = 1
        s = a
        for _ in range(self.n - 1):
            s = self.mul(s, s)
            r = self.mul(r, s)
        return r  # a^(2^n - 2); 0 for a = 0

    def reduction_matrix(self):
        """rows r (n of them) over 2n-1 columns: coefficient of x^r in x^k mod m."""
        cols = []
        for k in range(2 * self.n - 1):
            v = 1 << k
            for j in range(2 * self.n - 2, self.n - 1, -1):
                if (v >> j) & 1:
                    v ^= self.m << (j - self.n)
            cols.append(v)
        return [sum(((cols[k] >> r) & 1) << k for k in range(2 * self.n - 1)) for r in range(self.n)]

    def squaring_matrix(self):
        cols = [self.mul(1 << k, 1 << k) for k in range(self.n)]
        return [sum(((cols[k] >> r) & 1) << k for k in range(self.n)) for r in range(self.n)]


class GateList:
    def __init__(self, R):
        self.R = R
        self.gates = []
        self.zero = None

    def g(self, op, a, b=None):
        self.gates.append((op, a, a if b is None else b))
        return self.R + len(self.gates) - 1

    def const0(self):
        if self.zero is None:
            self.zero = self.g("XOR", 0, 0)
        return self.zero

    def xor_many(self, ws):
        if not ws:
            return self.const0()
        acc = ws[0]
        for w in ws[1:]:
            acc = self.g("XOR", acc, w)
        return acc

    def or_many(self, ws):
        acc = ws[0]
        for w in ws[1:]:
            acc = self.g("OR", acc, w)
        return acc

    def and_many(self, ws):
        acc = ws[0]
        for w in ws[1:]:
            acc = self.g("AND", acc, w)
        return acc

    def linmap(self, rows, ws):
        return [self.xor_many([ws[k] for k in range(len(ws)) if (r >> k) & 1]) for r in rows]

    def fmul(self, F, a, b):
        n = F.n
        c = []
        for k in range(2 * n - 1):
            terms = [self.g("AND", a[i], b[k - i]) for i in range(n) if 0 <= k - i < n]
            c.append(self.xor_many(terms))
        return self.linmap(F.reduction_matrix(), c)

    def finv(self, F, a):
        sq = F.squaring_matrix()
        s = self.linmap(sq, a)
        r = s
        for _ in range(F.n - 2):
            s = self.linmap(sq, s)
            r = self.fmul(F, r, s)
        return r

    def truth_tables(self, out):
        """Bit-parallel evaluation over all 2^R inputs; returns the truth table of wire `out` as int."""
        R = self.R
        size = 1 << R
        full = (1 << size) - 1
        last = {}
        for k, (op, a, b) in enumerate(self.gates):
            last[a] = k
            last[b] = k
        tt = {}
        for i in range(R):
            block = (1 << (1 << i)) - 1
            period = 1 << (i + 1)
            pat = block << (1 << i)
            v = 0
            # build by doubling
            v = pat
            length = period
            while length < size:
                v |= v << length
                length <<= 1
            tt[i] = v & full
        for k, (op, a, b) in enumerate(self.gates):
            x, y = tt[a], tt[b]
            if op == "AND":
                v = x & y
            elif op == "XOR":
                v = x ^ y
            elif op == "OR":
                v = x | y
            elif op == "NOT":
                v = x ^ full
            else:
                raise ValueError(op)
            w = R + k
            tt[w] = v
            for s in (a, b):
                if last.get(s) == k and s != out and s >= R:
                    tt.pop(s, None)
        return tt[out]


def build_E(F, build_D):
    """build_D(gl, wwires) -> output wire of D. Returns (gate list, output wire)."""
    n = F.n
    gl = GateList(3 * n)
    x = list(range(n))
    y = list(range(n, 2 * n))
    z = list(range(2 * n, 3 * n))
    t = [gl.g("XOR", z[i], gl.g("AND", x[i], y[i])) for i in range(n)]
    w = gl.fmul(F, t, gl.finv(F, x))
    d = build_D(gl, w)
    nzx = gl.or_many(x)
    nzz = gl.or_many(z)
    left = gl.g("AND", nzx, d)
    right = gl.g("AND", gl.g("NOT", nzx), gl.g("NOT", nzz))
    return gl, gl.g("OR", left, right)


def point_D(wstar):
    def build(gl, w):
        bits = [w[i] if (wstar >> i) & 1 else gl.g("NOT", w[i]) for i in range(len(w))]
        return gl.and_many(bits)
    return build


def masked_D(F, wstar, a, b):
    """D(w) = [a*w + (w AND b-pattern stuff) ...]: a second, less transparent uniquely satisfiable circuit:
    D(w) = [a * w = a * wstar] computed with a field multiplier (a != 0)."""
    target = F.mul(a, wstar)

    def build(gl, w):
        n = F.n
        one = gl.g("NOT", gl.const0())
        aw = [one if (a >> i) & 1 else gl.const0() for i in range(n)]
        p = gl.fmul(F, aw, w)
        bits = [p[i] if (target >> i) & 1 else gl.g("NOT", p[i]) for i in range(n)]
        return gl.and_many(bits)
    return build


def shear_matrix(F, wstar):
    """A(x,y,z) = (x, y, z + x*w) as 3n x 3n row-int matrix."""
    n = F.n
    rows = [1 << i for i in range(2 * n)]
    cols = [F.mul(1 << k, wstar) for k in range(n)]  # image of x = e_k
    for r in range(n):
        row = 1 << (2 * n + r)
        for k in range(n):
            if (cols[k] >> r) & 1:
                row |= 1 << k
        rows.append(row)
    return rows


def decode_w(F, L, rng):
    """From a valid L (T' standard), produce a point of the described set with x != 0 and solve for w."""
    n = F.n
    Linv = f2.inverse(L)
    mask = (1 << n) - 1
    while True:
        a, b = rng.getrandbits(n), rng.getrandbits(n)
        u = f2.matvec(Linv, a | (b << n) | ((a & b) << (2 * n)))
        x, y, z = u & mask, (u >> n) & mask, (u >> (2 * n)) & mask
        if x:
            return F.mul(z ^ (x & y), F.inv(x))


if __name__ == "__main__":
    rng = random.Random(2770)
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for n in range(2, nmax + 1):
        F = Field(n)
        for kind in ("point", "masked"):
            wstar = rng.getrandbits(n)
            if kind == "point":
                bd = point_D(wstar)
            else:
                bd = masked_D(F, wstar, rng.randrange(1, 1 << n), 0)
            gl, out = build_E(F, bd)
            glD = GateList(n)
            dsize = len(glD.gates) if bd(glD, list(range(n))) is None else len(glD.gates)
            tt = gl.truth_tables(out)
            A = shear_matrix(F, wstar)
            N = 3 * n
            exact = all(((tt >> u) & 1) == recover.in_graph(f2.matvec(A, u), n) for u in range(1 << N))
            count = bin(tt).count("1")
            oracle = lambda u, tt=tt: (tt >> u) & 1 == 1
            L, npts, nq = recover.recover_blackbox(oracle, n, rng)
            good = all(oracle(u) == recover.accepts_LT(L, u, n) for u in range(1 << N))
            wdec = decode_w(F, L, rng)
            print(f"n={n} D={kind} |D|={dsize} gates(E_D)={len(gl.gates)} overhead={len(gl.gates) - dsize} "
                  f"6n^3={6 * n ** 3} E_D==C_A:{exact} accepted={count}=2^{count.bit_length() - 1} "
                  f"recovery_exact:{good} queries={nq} w_decoded_ok:{wdec == wstar}", flush=True)
            assert exact and good and wdec == wstar and count == 1 << (2 * n)
