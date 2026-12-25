#!/usr/bin/env python3
"""SP470 S3 on K5: functions on the 10 edges of K5 and the complete-tree depth encoding of sp466 (tools/gen_t07_cnf.py, t07_stage.py)
generalised from 6 to n inputs. Standard library only.
Inputs: x1..x10 = edges 01 02 03 04 12 13 14 23 24 34; row t has x_(i+1) = bit i of t. Truth tables are Python ints (bit t = value on row t).
Encoding (unchanged from sp466 except that n is a parameter): complete binary tree of depth D in heap order (internal 1..2^D-1, leaves 2^D..2^(D+1)-1);
one-hot leaf selector over the 2n+2 labels x1, ~x1, ..., xn, ~xn, 0, 1 (mono: negated labels forbidden); a type bit per internal node (true = AND);
one value variable per node and row; child-order rule (left value vector <= right value vector, rows increasing)."""
import hashlib, itertools, os

EDGES = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
ENAME = ["e%d%d" % e for e in EDGES]
EIDX = {e: i for i, e in enumerate(EDGES)}
TRIANGLES = [tuple(EIDX[p] for p in itertools.combinations(c, 2)) for c in itertools.combinations(range(5), 3)]
CTL6_HEX = "e8a8e800e8888000"


def popcount(t):
    return bin(t).count("1")


def tt_from(fn, n):
    return sum(1 << t for t in range(1 << n) if fn(t))


def tri5(t):
    return any(all((t >> e) & 1 for e in tri) for tri in TRIANGLES)


def slice_fn(k):
    return lambda t: (popcount(t) > k) or (popcount(t) == k and tri5(t))


def thr_fn(k):
    return lambda t: popcount(t) >= k


def func(spec):
    """spec -> (truth table, n, input names)."""
    if spec == "tri5":
        return tt_from(tri5, 10), 10, ENAME
    if spec.startswith("slice"):
        return tt_from(slice_fn(int(spec[5:])), 10), 10, ENAME
    if spec.startswith("th"):
        return tt_from(thr_fn(int(spec[2:])), 10), 10, ["x%d" % (i + 1) for i in range(10)]
    if spec == "c6":
        return int(CTL6_HEX, 16), 6, ["x%d" % (i + 1) for i in range(6)]
    if spec == "c10":
        g = int(CTL6_HEX, 16)
        return tt_from(lambda t: (g >> (t & 63)) & 1, 10), 10, ["x%d" % (i + 1) for i in range(10)]
    raise ValueError(spec)


def layout(n, D):
    """Variable numbering, identical to the allocation order of sp466's clauses()."""
    R = 1 << n; NI = (1 << D) - 1; nlit = 2 * n + 2
    val = lambda v, t: (v - 1) * R + t + 1
    base = (2 * NI + 1) * R
    typ = lambda v: base + v
    sel = lambda l, j: base + NI + (l - NI - 1) * nlit + j + 1
    return R, NI, nlit, val, typ, sel, base + NI + (NI + 1) * nlit


def litval(n, j, t):
    if j == 2 * n: return 0
    if j == 2 * n + 1: return 1
    return ((t >> (j // 2)) & 1) ^ (j & 1)


def gen_clauses(TT, n, D, mono):
    """Yields clauses in exactly the order of sp466's clauses(); returns via StopIteration nothing. Aux (child-order) variables follow the layout block."""
    R, NI, nlit, val, typ, sel, top0 = layout(n, D)
    top = [top0]
    def new():
        top[0] += 1; return top[0]
    for l in range(NI + 1, 2 * NI + 2):
        yield [sel(l, j) for j in range(nlit)]
        for j in range(nlit):
            if mono and j < 2 * n and (j & 1): yield [-sel(l, j)]
            for k in range(j + 1, nlit): yield [-sel(l, j), -sel(l, k)]
            s = sel(l, j)
            for t in range(R): yield [-s, val(l, t) if litval(n, j, t) else -val(l, t)]
    for v in range(1, NI + 1):
        a = typ(v)
        for t in range(R):
            x, l, r = val(v, t), val(2 * v, t), val(2 * v + 1, t)
            yield [-a, -l, -r, x]; yield [-a, l, -x]; yield [-a, r, -x]; yield [a, -l, x]; yield [a, -r, x]; yield [a, l, r, -x]
        e = new(); yield [e]
        for t in range(R):
            l, r = val(2 * v, t), val(2 * v + 1, t)
            yield [-e, -l, r]
            if t + 1 < R:
                e2 = new(); yield [-e, l, r, e2]; yield [-e, -l, -r, e2]; e = e2
    for t in range(R): yield [val(1, t) if (TT >> t) & 1 else -val(1, t)]
    gen_clauses.top = top[0]


def write_cnf(TT, n, D, mono, path):
    """Writes DIMACS to path; returns (nvars, nclauses, sha256 hex)."""
    body = path + ".body"
    nc = 0
    with open(body, "w", buffering=1 << 22) as fh:
        buf = []
        for c in gen_clauses(TT, n, D, mono):
            buf.append(" ".join(map(str, c)) + " 0\n"); nc += 1
            if len(buf) >= 100000:
                fh.write("".join(buf)); buf = []
        fh.write("".join(buf))
    nv = gen_clauses.top
    h = hashlib.sha256()
    with open(path, "wb") as out, open(body, "rb") as src:
        hdr = ("p cnf %d %d\n" % (nv, nc)).encode()
        out.write(hdr); h.update(hdr)
        while True:
            b = src.read(1 << 22)
            if not b: break
            out.write(b); h.update(b)
    os.remove(body)
    return nv, nc, h.hexdigest()


def decode(model, n, D):
    """model: set of true variables -> tree ('l', j) | (op, left, right)."""
    R, NI, nlit, val, typ, sel, _ = layout(n, D)
    def build(v):
        if v > NI:
            js = [j for j in range(nlit) if sel(v, j) in model]
            assert len(js) == 1, (v, js)
            return ('l', js[0])
        return ('&' if typ(v) in model else '|', build(2 * v), build(2 * v + 1))
    return build(1)


def ev_all(T, n):
    """Truth table (int) of tree T on all 2^n rows, computed bit-parallel."""
    R = 1 << n; full = (1 << R) - 1
    lit = []
    for i in range(n):
        m = sum(1 << t for t in range(R) if (t >> i) & 1)
        lit += [m, full ^ m]
    lit += [0, full]
    def ev(T):
        if T[0] == 'l': return lit[T[1]]
        a, b = ev(T[1]), ev(T[2])
        return (a & b) if T[0] == '&' else (a | b)
    return ev(T)


def ev_rowwise(T, n):
    """Independent slow evaluator, one row at a time."""
    def ev(T, t):
        if T[0] == 'l': return litval(n, T[1], t)
        a, b = ev(T[1], t), ev(T[2], t)
        return (a & b) if T[0] == '&' else (a | b)
    return sum(ev(T, t) << t for t in range(1 << n))


def simplify(T, n):
    """Constant propagation; ('c', 0/1) for constants."""
    if T[0] == 'l':
        if T[1] == 2 * n: return ('c', 0)
        if T[1] == 2 * n + 1: return ('c', 1)
        return T
    a, b = simplify(T[1], n), simplify(T[2], n)
    if T[0] == '&':
        if a == ('c', 0) or b == ('c', 0): return ('c', 0)
        if a == ('c', 1): return b
        if b == ('c', 1): return a
    else:
        if a == ('c', 1) or b == ('c', 1): return ('c', 1)
        if a == ('c', 0): return b
        if b == ('c', 0): return a
    return (T[0], a, b)


def depth(T):
    return 0 if T[0] in ('l', 'c') else 1 + max(depth(T[1]), depth(T[2]))


def leaves(T):
    return 1 if T[0] in ('l', 'c') else leaves(T[1]) + leaves(T[2])


def show(T, names):
    if T[0] == 'c': return str(T[1])
    if T[0] == 'l':
        j = T[1]
        if j == 2 * len(names): return "0"
        if j == 2 * len(names) + 1: return "1"
        return ("~" if j & 1 else "") + names[j // 2]
    return "(%s %s %s)" % (show(T[1], names), T[0], show(T[2], names))


def has_neg(T, n):
    if T[0] == 'c': return False
    if T[0] == 'l': return T[1] < 2 * n and (T[1] & 1) == 1
    return has_neg(T[1], n) or has_neg(T[2], n)


def balanced(op, terms):
    if len(terms) == 1: return terms[0]
    h = (len(terms) + 1) // 2
    return (op, balanced(op, terms[:h]), balanced(op, terms[h:]))


def tri5_hand():
    """OR of the 10 triangles, each an AND of 3 edges: monotone, depth 6."""
    tris = [('&', ('l', 2 * a), ('&', ('l', 2 * b), ('l', 2 * c))) for a, b, c in TRIANGLES]
    return balanced('|', tris)
