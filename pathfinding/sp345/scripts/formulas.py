"""Polynomial bases F (over F2, multilinear masks) for the sepdim closure.

Usage: python3 -I formulas.py FAMILY ARGS... --B B [--tlim S] [--tests]
Families:
  bitphp_compact m l      Braun's Q_{m,l}: E_ii' = prod_t (1 + b_it + b_i't)
  bitphp_cnf m l          CNF clause polynomials, width 2l
  tseitin GRAPH           CNF of Tseitin mod 2, odd total charge on vertex 0
  uphp_cnf m n            unary PHP CNF: prod_j (1 + x_ij), x_ij x_i'j
  uphp_lin m n            pigeon axioms 1 + sum_j x_ij (width-1 cover), x_ij x_i'j
  uphp_fun m n            uphp_lin plus same-row exclusions x_ij x_ij'
  tseitin3 GRAPH          Tseitin mod 3 (3 Boolean vars per edge), CNF, charge 1 at vertex 0
Graphs: K4, K33, prism, petersen
"""
import itertools
import sys


def pmul(a, b):
    out = set()
    for x in a:
        for y in b:
            out ^= {x | y}
    return out


def lit_true(var, val):
    """Indicator polynomial of x_var == val."""
    return {1 << var} if val == 1 else {0, 1 << var}


def indicator(assign):
    p = {0}
    for var, val in assign:
        p = pmul(p, lit_true(var, val))
    return p


GRAPHS = {
    "K4": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    "K33": [(a, b) for a in range(3) for b in range(3, 6)],
    "prism": [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)],
    "petersen": [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    + [(i, i + 5) for i in range(5)],
}


def bitphp_compact(m, l):
    v = m * l
    ax = []
    for i, j in itertools.combinations(range(m), 2):
        p = {0}
        for t in range(l):
            p = pmul(p, {0, 1 << (i * l + t), 1 << (j * l + t)})
        ax.append(p)
    return v, ax


def bitphp_cnf(m, l):
    v = m * l
    ax = []
    for i, j in itertools.combinations(range(m), 2):
        for z in range(1 << l):
            assign = [(i * l + t, (z >> t) & 1) for t in range(l)] + [(j * l + t, (z >> t) & 1) for t in range(l)]
            ax.append(indicator(assign))
    return v, ax


def row_linear_basis(m, l, k):
    """Braun's L_k: monomials with at most one bit per row, degree <= k."""
    out = []
    for d in range(k + 1):
        for rows in itertools.combinations(range(m), d):
            for bits in itertools.product(range(l), repeat=d):
                mask = 0
                for r, b in zip(rows, bits):
                    mask |= 1 << (r * l + b)
                out.append({mask})
    return out


def tseitin(edges):
    nv = max(max(e) for e in edges) + 1
    charge = [0] * nv
    charge[0] = 1
    ax = []
    for u in range(nv):
        inc = [i for i, e in enumerate(edges) if u in e]
        for vals in itertools.product((0, 1), repeat=len(inc)):
            if sum(vals) % 2 != charge[u]:
                ax.append(indicator(list(zip(inc, vals))))
    return len(edges), ax


def tseitin3(edges):
    """Edge e has vars 3e+a (a in F3) meaning y_e = a; orientation u->w for (u,w)."""
    nv = max(max(e) for e in edges) + 1
    charge = [0] * nv
    charge[0] = 1
    ax = []
    for e in range(len(edges)):
        ax.append(pmul(pmul({0, 1 << (3 * e)}, {0, 1 << (3 * e + 1)}), {0, 1 << (3 * e + 2)}))
        for a, b in itertools.combinations(range(3), 2):
            ax.append({(1 << (3 * e + a)) | (1 << (3 * e + b))})
    for u in range(nv):
        inc = [(i, 1 if e[0] == u else -1) for i, e in enumerate(edges) if u in e]
        for vals in itertools.product(range(3), repeat=len(inc)):
            if sum(s * a for (i, s), a in zip(inc, vals)) % 3 != charge[u]:
                mask = 0
                for (i, s), a in zip(inc, vals):
                    mask |= 1 << (3 * i + a)
                ax.append({mask})
    return 3 * len(edges), ax


def uphp(m, n, kind):
    v = m * n
    x = lambda i, j: i * n + j
    ax = []
    for i in range(m):
        if kind == "cnf":
            p = {0}
            for j in range(n):
                p = pmul(p, {0, 1 << x(i, j)})
            ax.append(p)
        else:
            ax.append({0} | {1 << x(i, j) for j in range(n)})
    for j in range(n):
        for i, i2 in itertools.combinations(range(m), 2):
            ax.append({(1 << x(i, j)) | (1 << x(i2, j))})
    if kind == "fun":
        for i in range(m):
            for j, j2 in itertools.combinations(range(n), 2):
                ax.append({(1 << x(i, j)) | (1 << x(i, j2))})
    return v, ax


def matching_basis(m, n, k):
    """Monomials that are partial matchings (distinct pigeons, distinct holes), degree <= k."""
    out = []
    for d in range(k + 1):
        for rows in itertools.combinations(range(m), d):
            for cols in itertools.permutations(range(n), d):
                mask = 0
                for r, c in zip(rows, cols):
                    mask |= 1 << (r * n + c)
                out.append({mask})
    return out


def emit(v, B, tlim, ax, tests):
    lines = [f"{v} {B} {tlim}", str(len(ax))]
    for p in ax:
        lines.append(" ".join([str(len(p))] + [str(t) for t in sorted(p)]))
    lines.append(str(len(tests)))
    for name, vecs in tests:
        lines.append(f"{name} {len(vecs)}")
        for p in vecs:
            lines.append(" ".join([str(len(p))] + [str(t) for t in sorted(p)]))
    return "\n".join(lines) + "\n"


def build(argv):
    fam = argv[0]
    B = int(argv[argv.index("--B") + 1])
    tlim = float(argv[argv.index("--tlim") + 1]) if "--tlim" in argv else 3600
    want_tests = "--tests" in argv
    tests = []
    if fam.startswith("bitphp"):
        m, l = int(argv[1]), int(argv[2])
        v, ax = bitphp_compact(m, l) if fam == "bitphp_compact" else bitphp_cnf(m, l)
        if want_tests:
            for k in range(1, B + 1):
                tests.append((f"L{k}", row_linear_basis(m, l, k)))
    elif fam == "tseitin":
        v, ax = tseitin(GRAPHS[argv[1]])
    elif fam == "tseitin3":
        v, ax = tseitin3(GRAPHS[argv[1]])
    elif fam.startswith("uphp"):
        m, n = int(argv[1]), int(argv[2])
        v, ax = uphp(m, n, fam.split("_")[1])
        if want_tests:
            for k in range(1, B + 1):
                tests.append((f"Match{k}", matching_basis(m, n, k)))
    else:
        raise SystemExit("unknown family")
    return v, B, tlim, ax, tests


if __name__ == "__main__":
    v, B, tlim, ax, tests = build(sys.argv[1:])
    sys.stdout.write(emit(v, B, tlim, ax, tests))
