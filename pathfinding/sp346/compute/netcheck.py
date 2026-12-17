"""Sanity check for card C6 (Zhou Lemma 7.15 on the hub's BinaryCircuit): build the exact trivalent bit
network of a random binary circuit, contract it exactly (integers, then also mod 2), compare with the
circuit on every input, and check volume <= 16 (s + N + 1)."""
import itertools
import random

EQ3 = {(a, b, c): int(a == b == c) for a in (0, 1) for b in (0, 1) for c in (0, 1)}


def build(N, gates, out):
    """gates: list of (op4, left, right) with op4[2a+b]; wires 0..N-1 inputs, N+j gate j.
    Returns (vertices, n_internal, ext) where a vertex is (list of variable ids, table dict) and the
    exterior variables are ids 0..N-1."""
    s = len(gates)
    verts = []
    nxt = [N]

    def newvar():
        nxt[0] += 1
        return nxt[0] - 1

    # consumer slots per source wire: each consumer gets its own variable id
    uses = {w: [] for w in range(N + s)}
    gate_args = []
    for j, (op, l, r) in enumerate(gates):
        args = []
        for src in (l, r):
            v = newvar()
            if src < N + j:
                uses[src].append(v)
            else:  # wire not computed yet: reads false
                verts.append(([v], {(0,): 1, (1,): 0}))
            args.append(v)
        gate_args.append(args)
    out_var = None
    if out < N + s:
        out_var = newvar()
        uses[out].append(out_var)
        verts.append(([out_var], {(0,): 0, (1,): 1}))
    else:
        verts.append(([], {(): 0}))
    prod = {}
    for j, (op, l, r) in enumerate(gates):
        c = newvar()
        prod[N + j] = c
        a, b = gate_args[j]
        verts.append(([a, b, c], {(x, y, z): int(z == op[2 * x + y]) for x in (0, 1) for y in (0, 1) for z in (0, 1)}))
    for w in range(N + s):
        root = w if w < N else prod[w]
        cons = uses[w]
        if not cons:
            verts.append(([root], {(0,): 1, (1,): 1}))
            continue
        # chain of equality vertices: root -> cons[0..d-1]
        cur = root
        for k, cv in enumerate(cons):
            if k == len(cons) - 1:
                # merge cur and cv: rename cv to cur in every vertex
                for i, (vs, t) in enumerate(verts):
                    verts[i] = ([cur if x == cv else x for x in vs], t)
            else:
                nv = newvar()
                verts.append(([cur, cv, nv], EQ3))
                cur = nv
    allvars = set(x for vs, _ in verts for x in vs)
    internal = allvars - set(range(N))
    return verts, internal


def contract(verts, internal, x):
    factors = []
    for vs, t in verts:
        fixed = {}
        for assign, val in t.items():
            ok = True
            red = []
            for v, b in zip(vs, assign):
                if v < len(x):
                    if x[v] != b:
                        ok = False
                        break
                else:
                    red.append((v, b))
            if ok:
                key = tuple(red)
                fixed[key] = fixed.get(key, 0) + val
        fvars = [v for v in vs if v >= len(x)]
        # dedupe repeated variables in one factor (a vertex may see the same wire twice)
        f2 = {}
        for key, val in fixed.items():
            d = {}
            ok = True
            for v, b in key:
                if d.setdefault(v, b) != b:
                    ok = False
            if ok:
                k2 = tuple(sorted(d.items()))
                f2[k2] = f2.get(k2, 0) + val
        factors.append((sorted(set(fvars)), f2))
    for v in sorted(internal):
        touch = [f for f in factors if v in f[0]]
        rest = [f for f in factors if v not in f[0]]
        vs = sorted(set(u for f in touch for u in f[0]) - {v})
        tab = {}
        for assign in itertools.product((0, 1), repeat=len(vs)):
            base = dict(zip(vs, assign))
            tot = 0
            for b in (0, 1):
                full = dict(base)
                full[v] = b
                p = 1
                for fv, ft in touch:
                    p *= ft.get(tuple((u, full[u]) for u in fv), 0)
                    if not p:
                        break
                tot += p
            tab[tuple(zip(vs, assign))] = tot
        factors = rest + [(vs, tab)]
    res = 1
    for fv, ft in factors:
        res *= ft.get((), 0)
    return res


def ev(N, gates, out, x):
    w = list(x)
    for op, l, r in gates:
        w.append(op[2 * (w[l] if l < len(w) else 0) + (w[r] if r < len(w) else 0)])
    return w[out] if out < len(w) else 0


random.seed(346)
worst = 0.0
bad = 0
for trial in range(1500):
    N = random.randint(1, 4)
    s = random.randint(0, 7)
    gates = []
    for j in range(s):
        op = [random.randint(0, 1) for _ in range(4)]
        hi = N + j + (1 if random.random() < 0.05 else 0)  # sometimes read a missing wire
        gates.append((op, random.randrange(hi), random.randrange(hi)))
    out = random.randrange(N + s + 1)
    verts, internal = build(N, gates, out)
    assert all(len(vs) <= 3 for vs, _ in verts)
    occ = {}
    for vs, _ in verts:
        for v in vs:
            occ[v] = occ.get(v, 0) + 1
    assert all(occ[v] == 2 for v in internal) and all(occ.get(i, 0) == 1 for i in range(N))
    nwires = len(internal)
    vol = len(verts) + nwires + N
    worst = max(worst, vol / (s + N + 1))
    if vol > 16 * (s + N + 1):
        bad += 1
    for x in itertools.product((0, 1), repeat=N):
        c = contract(verts, internal, x)
        if c != ev(N, gates, out, x):
            bad += 1
            print("MISMATCH", N, gates, out, x, c)
            break
print("trials 1500, failures", bad, "max volume/(s+N+1) = %.2f" % worst)
