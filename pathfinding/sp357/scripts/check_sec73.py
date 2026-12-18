#!/usr/bin/env python3
"""Sanity checks of our reading of Zhou arXiv:2611.38525v3, Section 7.3.

Part A (Lemma 7.15): random fan-in-2 circuits over the full binary basis are turned into
trivalent bit networks by the construction in the proof (gate tables 1{c=g(a,b)}, chains of
3-index equality tables at every source, constant-one tables on unused sources, output pinned
by (0,1)). The network is contracted with numpy and compared with the truth tensor. The
contraction is done over the integers; an exact 0/1 match implies equality over every field.
Volume = vertices + internal wires + exterior wires is checked against 10 s + 3 N + 5.

Part B (Lemma 7.16): the same network with selector legs contracted against unary tables,
compared with sum_z prod_j w_j(z_j) f(E(x,z)) over F_3 and F_2.

Part C (Lemma 7.20 reduction identity): T_D(u,v) = sum_{J,A,B} Tag(J,u;A) Tag(J,v;B) Ord(A,B),
by brute force for h = 1 and by matrix contraction for h = 2.

Part D (Theorem 7.22 encoding): the unit-clause formula F_z built bit by bit in the encoding of
Definition 7.21, decided by a generic unit-CNF decider that parses the bit string; checks the
length M = 2n(2h+2), the zero-or-one promise (h = 1, by enumerating assignments), the selector
identity (50) over the integers (exhaustive for h = 1, random and planted inputs for h = 2, 3).

Part E (hub circuit type): random PEqualNP.CircuitLowerBounds circuits with fan-in <= 2 (all GateOps,
dangling wire indices read false), translated to B2 and then to networks, compared with hub eval.

This checks our reading of the definitions and the in-paper steps, not the imported bound (49).
"""
import itertools
import sys

import numpy as np

RNG = np.random.default_rng(357)


# ---------------------------------------------------------------- networks
class Net:
    """Vertices with tables (numpy arrays of shape (2,)*arity); positions (v, i).

    pair: dict position -> position for internal wires (symmetric).
    ext: list of positions, the exterior wires in order.
    """

    def __init__(self):
        self.tables = []
        self.pair = {}
        self.ext = []

    def add(self, table):
        self.tables.append(np.asarray(table, dtype=np.int64))
        return len(self.tables) - 1

    def wire(self, p, q):
        assert p != q and p not in self.pair and q not in self.pair
        self.pair[p] = q
        self.pair[q] = p

    def check(self, trivalent=True):
        pos = [(v, i) for v, t in enumerate(self.tables) for i in range(t.ndim)]
        free = [p for p in pos if p not in self.pair]
        assert sorted(free) == sorted(self.ext), "exterior positions mismatch"
        assert len(set(self.ext)) == len(self.ext)
        if trivalent:
            assert all(t.ndim <= 3 for t in self.tables)

    def volume(self):
        return len(self.tables) + len(self.pair) // 2 + len(self.ext)

    def contract(self):
        label = {}
        nxt = 0
        for p, q in self.pair.items():
            if p not in label:
                label[p] = label[q] = nxt
                nxt += 1
        out = []
        for p in self.ext:
            label[p] = nxt
            out.append(nxt)
            nxt += 1
        assert nxt <= 52, "too many labels for numpy.einsum"
        args = []
        for v, t in enumerate(self.tables):
            args.append(t)
            args.append([label[(v, i)] for i in range(t.ndim)])
        args.append(out)
        return np.einsum(*args, optimize="greedy")


EQ3 = np.zeros((2, 2, 2), dtype=np.int64)
EQ3[0, 0, 0] = EQ3[1, 1, 1] = 1
ONE1 = np.array([1, 1])
PIN = np.array([0, 1])


def fanout(net, src_pos, consumers, exterior_source):
    """Give every consumer position a copy of the bit at src_pos.

    exterior_source: src_pos is None and the bit is an exterior input; one free position of the
    copy structure is then appended to net.ext (caller fixes the order afterwards).
    Returns the exterior position (for inputs) or None.
    """
    k = len(consumers)
    if exterior_source:
        if k == 0:
            v = net.add(ONE1)
            return (v, 0)
        if k == 1:
            return consumers[0]
        # chain of k-1 equality vertices with k+1 free positions
        chain = [net.add(EQ3) for _ in range(k - 1)]
        for a, b in zip(chain, chain[1:]):
            net.wire((a, 2), (b, 0))
        free = [(chain[0], 0)] + [(c, 1) for c in chain] + [(chain[-1], 2)]
        for p, c in zip(free[1:], consumers):
            net.wire(p, c)
        return free[0]
    if k == 0:
        v = net.add(ONE1)
        net.wire(src_pos, (v, 0))
        return None
    if k == 1:
        net.wire(src_pos, consumers[0])
        return None
    chain = [net.add(EQ3) for _ in range(k - 1)]
    for a, b in zip(chain, chain[1:]):
        net.wire((a, 2), (b, 0))
    free = [(chain[0], 0)] + [(c, 1) for c in chain] + [(chain[-1], 2)]
    net.wire(src_pos, free[0])
    for p, c in zip(free[1:], consumers):
        net.wire(p, c)
    return None


def random_circuit(N, s):
    """Gates: (arity, inputs, truth table). Arity 0, 1 or 2; inputs index earlier wires."""
    gates = []
    for g in range(s):
        avail = N + g
        r = RNG.random()
        if r < 0.05 or avail == 0:
            gates.append((0, (), (int(RNG.integers(2)),)))
        elif r < 0.2:
            gates.append((1, (int(RNG.integers(avail)),), tuple(int(b) for b in RNG.integers(0, 2, 2))))
        else:
            a = int(RNG.integers(avail))
            b = int(RNG.integers(avail))  # repeats allowed
            gates.append((2, (a, b), tuple(int(t) for t in RNG.integers(0, 2, 4))))
    out = int(RNG.integers(N + s)) if RNG.random() < 0.15 else N + s - 1
    return gates, out


def eval_circuit(N, gates, out, x):
    w = list(x)
    for ar, ins, tt in gates:
        idx = 0
        for i in ins:
            idx = 2 * idx + w[i]
        w.append(tt[idx])
    return w[out]


def gate_table(ar, tt):
    t = np.zeros((2,) * (ar + 1), dtype=np.int64)
    for a in itertools.product((0, 1), repeat=ar):
        idx = 0
        for b in a:
            idx = 2 * idx + b
        t[a + (tt[idx],)] = 1
    return t


def circuit_network(N, gates, out):
    """Lemma 7.15 construction. Exterior order = input order."""
    net = Net()
    gv = [net.add(gate_table(ar, tt)) for ar, ins, tt in gates]
    consumers = {w: [] for w in range(N + len(gates))}
    for g, (ar, ins, tt) in enumerate(gates):
        for slot, i in enumerate(ins):
            consumers[i].append((gv[g], slot))
    pin = net.add(PIN)
    consumers[out].append((pin, 0))
    ext = []
    for i in range(N):
        ext.append(fanout(net, None, consumers[i], True))
    for g, (ar, ins, tt) in enumerate(gates):
        fanout(net, (gv[g], ar), consumers[N + g], False)
    net.ext = ext
    net.check()
    return net


def part_a(trials=400):
    worst = 0.0
    for t in range(trials):
        N = int(RNG.integers(1, 5))
        s = int(RNG.integers(0, 6))
        if N + s == 0:
            continue
        gates, out = random_circuit(N, s)
        net = circuit_network(N, gates, out)
        T = net.contract()
        for x in itertools.product((0, 1), repeat=N):
            assert int(T[x]) == eval_circuit(N, gates, out, x), (N, gates, out, x)
        vol = net.volume()
        assert vol <= 10 * s + 3 * N + 5, (vol, s, N)
        worst = max(worst, vol / (s + N))
    return worst


def part_b(trials=200):
    """f = circuit output on (x, z) (E = identity, D = all), weights w_j."""
    for t in range(trials):
        n = int(RNG.integers(1, 3))
        r = int(RNG.integers(0, 3))
        s = int(RNG.integers(1, 5))
        gates, out = random_circuit(n + r, s)
        net = circuit_network(n + r, gates, out)
        for p in (2, 3):
            wts = [np.array([1, p - 1]) for _ in range(r)]  # w(z) = (-1)^z mod p
            net2 = Net()
            net2.tables = list(net.tables)
            net2.pair = dict(net.pair)
            for j in range(r):
                v = net2.add(wts[j])
                net2.wire(net.ext[n + j], (v, 0))
            net2.ext = net.ext[:n]
            net2.check()
            T = net2.contract() % p
            for x in itertools.product((0, 1), repeat=n):
                tot = 0
                for z in itertools.product((0, 1), repeat=r):
                    wz = 1
                    for j in range(r):
                        wz *= int(wts[j][z[j]])
                    tot += wz * eval_circuit(n + r, gates, out, x + z)
                assert int(T[x]) == tot % p
            assert net2.volume() <= net.volume() + r
    return True


# ---------------------------------------------------------------- Tag, D_h, encoding
def bits_to_int(b):
    v = 0
    for t in b:
        v = 2 * v + t
    return v


def tag(h, J, X, Y):
    """J: list of n ints (tags), X: list of n payload ints, Y: list of n payload ints (index j)."""
    n = 2 ** h
    if sorted(J) != list(range(n)):
        return 0
    return int(all(X[i] == Y[J[i]] for i in range(n)))


def dist(words):
    return int(len(set(words)) == len(words))


def part_c():
    # h = 1: brute force over all bits, as in the paper's contraction formula
    h, n = 1, 2
    for u in itertools.product(range(2 ** h), repeat=n):
        for v in itertools.product(range(2 ** h), repeat=n):
            tot = 0
            for J in itertools.product(range(n), repeat=n):
                for A in itertools.product(range(2 ** h), repeat=n):
                    for B in itertools.product(range(2 ** h), repeat=n):
                        pairs = [(A[j], B[j]) for j in range(n)]
                        inc = all(pairs[j] < pairs[j + 1] for j in range(n - 1))
                        tot += tag(h, J, u, A) * tag(h, J, v, B) * int(inc)
            assert tot == dist(list(zip(u, v))), (u, v, tot)
    # h = 2: Tag as a 0/1 array indexed [J, u, A] (each 256 values), contraction by matmul
    h, n = 2, 4
    R = range(4)
    allw = list(itertools.product(R, repeat=n))
    idx = {w: k for k, w in enumerate(allw)}
    Tg = np.zeros((256, 256, 256), dtype=np.int8)
    for J in itertools.permutations(range(n)):
        jk = idx[J]
        for A in allw:
            u = tuple(A[J[i]] for i in range(n))
            Tg[jk, idx[u], idx[A]] = 1
    Ord = np.zeros((256, 256), dtype=np.int64)
    for A in allw:
        for B in allw:
            pairs = [(A[j], B[j]) for j in range(n)]
            Ord[idx[A], idx[B]] = int(all(pairs[j] < pairs[j + 1] for j in range(n - 1)))
    TD = np.zeros((256, 256), dtype=np.int64)
    for J in itertools.permutations(range(n)):
        M = Tg[idx[J]].astype(np.int64)
        TD += M @ Ord @ M.T
    # Non-bijective J rows of Tg are all zero; check that and compare with distinctness.
    assert Tg.sum() == 24 * 256
    for u in allw:
        for v in allw:
            assert TD[idx[u], idx[v]] == dist(list(zip(u, v)))
    return True


def encode(h, J, X, Y, z):
    """Bit string of F_z per Theorem 7.22's proof; clauses: n positive then n negative."""
    n = 2 ** h

    def bits(v, k):
        return [(v >> (k - 1 - t)) & 1 for t in range(k)]

    out = []
    for i in range(n):
        out += [0] + [0] + bits(J[i], h) + bits(X[i], h)  # sign 0, name (0, j_i, x_i)
    for j in range(n):
        if z[j]:
            out += [1] + [0] + bits(j, h) + bits(Y[j], h)
        else:
            out += [1] + [1] + bits(j, h) + [0] * h
    return out


def unit_sat_from_bits(bits, m, w):
    """Generic decider for m unit clauses with w-bit names; parses the string."""
    assert len(bits) == m * (w + 1)
    pos, neg = set(), set()
    for c in range(m):
        rec = bits[c * (w + 1):(c + 1) * (w + 1)]
        name = tuple(rec[1:])
        (neg if rec[0] else pos).add(name)
    return int(not (pos & neg)), pos, neg


def count_models(pos, neg):
    vars_ = sorted(pos | neg)
    cnt = 0
    for a in itertools.product((0, 1), repeat=len(vars_)):
        asg = dict(zip(vars_, a))
        if all(asg[p] == 1 for p in pos) and all(asg[q] == 0 for q in neg):
            cnt += 1
    return cnt


def check_50(h, J, X, Y, check_promise=False):
    n = 2 ** h
    m, w = 2 * n, 2 * h + 1
    tot = 0
    for z in itertools.product((0, 1), repeat=n):
        b = encode(h, J, X, Y, z)
        assert len(b) == 2 * n * (2 * h + 2)
        U, pos, neg = unit_sat_from_bits(b, m, w)
        if check_promise:
            c = count_models(pos, neg)
            assert c == U and c <= 1
        tot += (-1) ** sum(z) * U
    assert tot == tag(h, J, X, Y), (h, J, X, Y, tot)
    return tot


def part_d():
    h, n = 1, 2
    ones = 0
    for J in itertools.product(range(n), repeat=n):
        for X in itertools.product(range(2), repeat=n):
            for Y in itertools.product(range(2), repeat=n):
                ones += check_50(h, list(J), list(X), list(Y), check_promise=True)
    res = {1: ("exhaustive", 2 ** 6, ones)}
    for h, trials in ((2, 3000), (3, 300)):
        n = 2 ** h
        ones = 0
        for t in range(trials):
            if t % 2 == 0:  # planted: a bijection with matching payloads, sometimes perturbed
                J = list(RNG.permutation(n))
                Y = [int(a) for a in RNG.integers(0, 2 ** h, n)]
                X = [Y[J[i]] for i in range(n)]
                if t % 4 == 0:
                    i = int(RNG.integers(n))
                    if RNG.random() < 0.5:
                        X[i] ^= 1
                    else:
                        J[i] = int(RNG.integers(n))
            else:
                J = [int(a) for a in RNG.integers(0, n, n)]
                X = [int(a) for a in RNG.integers(0, 2 ** h, n)]
                Y = [int(a) for a in RNG.integers(0, 2 ** h, n)]
            ones += check_50(h, J, X, Y, check_promise=(h == 2 and t < 200))
        res[h] = ("random+planted", trials, ones)
    return res


# ---------------------------------------------------------------- hub circuit semantics
# Mirrors PEqualNP.CircuitLowerBounds (Defs/CircuitLowerBounds.lean): wires 0..n-1 are inputs, gate j
# adds wire n+j, a wire index that does not exist yet reads false, output past the end reads false.
def hub_op_eval(op, vals):
    kind, m = op
    cnt = sum(vals)
    if kind == "and":
        return int(all(vals))
    if kind == "or":
        return int(any(vals))
    if kind == "not":
        return int(not (vals[0] if vals else 0))
    if kind == "mod":
        return int((cnt % m if m != 0 else cnt) == 0)  # Lean: n % 0 = n
    if kind == "maj":
        return int(len(vals) <= 2 * cnt)
    raise ValueError(kind)


def hub_eval(n, gates, out, x):
    w = list(x)
    for op, ins in gates:
        w.append(hub_op_eval(op, [w[i] if i < len(w) else 0 for i in ins]))
    return w[out] if out < len(w) else 0


def hub_to_b2(n, gates, out):
    """Hub circuit with fan-in <= 2 -> B2 circuit for random_circuit's format (same gate count)."""
    b2 = []
    for j, (op, ins) in enumerate(gates):
        avail = n + j
        real = sorted({i for i in ins if i < avail})
        tt = []
        for a in itertools.product((0, 1), repeat=len(real)):
            val = dict(zip(real, a))
            tt.append(hub_op_eval(op, [val.get(i, 0) if i < avail else 0 for i in ins]))
        b2.append((len(real), tuple(real), tuple(tt)))
    if out < n + len(gates):
        return b2, out, 0
    b2.append((0, (), (0,)))  # output past the end reads false: one constant gate
    return b2, n + len(gates), 1


def part_e(trials=300):
    ops = [("and", 0), ("or", 0), ("not", 0), ("maj", 0)] + [("mod", m) for m in range(0, 4)]
    worst = 0.0
    for t in range(trials):
        n = int(RNG.integers(1, 4))
        s = int(RNG.integers(0, 5))
        gates = []
        for j in range(s):
            op = ops[int(RNG.integers(len(ops)))]
            k = int(RNG.integers(0, 3))
            ins = [int(RNG.integers(0, n + j + 2)) for _ in range(k)]  # may point past the end
            gates.append((op, ins))
        out = int(RNG.integers(0, n + s + 1))  # may be past the end
        b2, out2, extra = hub_to_b2(n, gates, out)
        net = circuit_network(n, b2, out2)
        T = net.contract()
        for x in itertools.product((0, 1), repeat=n):
            assert int(T[x]) == hub_eval(n, gates, out, x), (n, gates, out, x)
        assert net.volume() <= 10 * (s + extra) + 3 * n + 5
        worst = max(worst, net.volume() / (s + n))
    return worst


def main():
    print("numpy", np.__version__)
    worst = part_e()
    print("E  hub Circuit semantics (fan-in <= 2, all GateOps, dangling wires): 300 cases OK;"
          " max volume/(size+n) =", round(worst, 3))
    worst = part_a()
    print("A  Lemma 7.15: 400 random circuits OK; max volume/(s+N) =", round(worst, 3))
    part_b()
    print("B  Lemma 7.16: 200 random (circuit, selector weights) cases OK over F_2 and F_3")
    part_c()
    print("C  Lemma 7.20 identity: h=1 brute force OK, h=2 (65536 inputs) OK")
    res = part_d()
    for h, (kind, cnt, ones) in sorted(res.items()):
        print(f"D  Thm 7.22 encoding + (50): h={h} {kind}, {cnt} inputs, Tag=1 on {ones}; OK")
    print("ALL OK")


if __name__ == "__main__":
    sys.exit(main())
