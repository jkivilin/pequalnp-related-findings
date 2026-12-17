"""Independent reference for sepdim.c on small inputs (same input format).

Algorithm: start from the degree-B Nullstellensatz span {ML(m*F)}, then repeat
  S <- S + span{ML(x_j q) : q in S, deg q <= B-1}
computing S cap ML_{<=B-1} from a fully reduced echelon basis each round,
until the dimension is stable. Polynomials are Python sets of monomial masks.
"""
import itertools
import sys


def read(path):
    tok = open(path).read().split()
    pos = 0

    def nxt():
        nonlocal pos
        pos += 1
        return tok[pos - 1]

    v, B, _ = int(nxt()), int(nxt()), nxt()
    ax = []
    for _ in range(int(nxt())):
        ax.append({int(nxt()) for _ in range(int(nxt()))})
    tests = []
    if pos < len(tok):
        for _ in range(int(nxt())):
            name, nv = nxt(), int(nxt())
            tests.append((name, [{int(nxt()) for _ in range(int(nxt()))} for _ in range(nv)]))
    return v, B, ax, tests


def deg(p):
    return max((bin(t).count("1") for t in p), default=0)


def key(t):
    return (bin(t).count("1"), t)


class Echelon:
    def __init__(self):
        self.rows = {}  # lead monomial -> set

    def reduce(self, p):
        p = set(p)
        while p:
            lead = max(p, key=key)
            if lead not in self.rows:
                return p, lead
            p ^= self.rows[lead]
        return p, None

    def add(self, p):
        p, lead = self.reduce(p)
        if lead is None:
            return False
        self.rows[lead] = p
        return True


def closure(v, B, ax):
    E = Echelon()
    for F in ax:
        dF = deg(F)
        if dF > B:
            continue
        for d in range(B - dF + 1):
            for c in itertools.combinations(range(v), d):
                m = sum(1 << i for i in c)
                prod = set()
                for t in F:
                    prod ^= {t | m}
                E.add(prod)
    while True:
        before = len(E.rows)
        low = [p for lead, p in list(E.rows.items()) if bin(lead).count("1") <= B - 1]
        for q in low:
            for j in range(v):
                prod = set()
                for t in q:
                    prod ^= {t | (1 << j)}
                E.add(prod)
        if len(E.rows) == before:
            return E


def main():
    v, B, ax, tests = read(sys.argv[1])
    E = closure(v, B, ax)
    refuted = 0 in E.rows
    print(f"REF V {v} B {B} pivots {len(E.rows)} refuted {int(refuted)}")
    for k in range(B + 1):
        nml = sum(1 for d in range(k + 1) for _ in itertools.combinations(range(v), d))
        cnt = sum(1 for lead in E.rows if bin(lead).count("1") <= k)
        print(f"k {k} nML {nml} dimC {cnt} sep {nml - cnt}")
    for name, vecs in tests:
        F = Echelon()
        F.rows = dict(E.rows)
        zero = sum(1 for p in vecs if not F.add(p))
        print(f"test {name} dimU {len(vecs)} dim_U_cap_C {zero} separated {int(zero == 0)}")


if __name__ == "__main__":
    main()
