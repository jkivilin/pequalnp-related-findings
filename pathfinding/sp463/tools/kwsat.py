#!/usr/bin/env python3
"""SP463: SAT encoding of "the three-valued Karchmer-Wigderson game of a symmetric function, restricted to prime implicants
(Alice) x prime implicates (Bob), has a protocol of depth at most d". Independent of the formula encoders; no symmetry
rule. Self-contained (needs python-sat unless --cnf).

Game: Alice holds a prime implicant a, Bob a prime implicate b (ternary vectors, * = undetermined); they must output a
coordinate c where a and b are both determined and differ. [Ikenmeyer-Komarath-Saurabh: the least depth of a hazard-free
formula equals the communication complexity of this game, and the restriction to primes loses nothing; cited.]
Encoding: complete binary tree, internal nodes 1..2^d - 1 (heap order), leaves 2^d..2^(d+1) - 1.
  alice[v]          who speaks at internal node v
  ra[v, a], cb[v, b] the bit the speaker would send at v on input a (resp. b)
  reach[v, a, b]    the pair (a, b) arrives at node v      (only implications forward are needed)
  out[l, c]         the coordinate output at leaf l (exactly one)
Clauses: reach[1, a, b]; reach[v] & alice[v] & ra[v, a] -> reach[2v + 1], & not ra -> reach[2v]; same with cb when Bob speaks;
at a leaf: reach[l, a, b] & out[l, c] -> c is a legal answer for (a, b) (a unit clause forbidding the combination otherwise).
Soundness: a protocol of depth <= d embeds in the complete tree (a node that stops early sends a fixed bit and
copies its answer to all leaves below); it sets the variables so that reach is exactly "arrives", and all clauses
hold. Conversely a satisfying assignment IS a protocol: following alice / ra / cb from the root, every pair arrives at a
leaf whose reach variable is forced true by the implications, and the leaf's output is then legal for it.
Usage: kwsat.py N WEIGHTS(comma) D OUT.jsonl [--cnf FILE]
A SAT answer is checked by simulating the decoded protocol on every pair."""
import itertools, json, sys, time
def main():
    n = int(sys.argv[1]); S = set(int(w) for w in sys.argv[2].split(',')); d = int(sys.argv[3]); out = sys.argv[4]
    f = lambda x: int(sum(x) in S)
    tern = list(itertools.product((0, 1, 2), repeat=n))
    def forced(a):
        vals = {f(r) for r in itertools.product(*[(0, 1) if c == 2 else (c,) for c in a])}
        return vals.pop() if len(vals) == 1 else None
    F = {a: forced(a) for a in tern}
    below = lambda a, b: all(x == 2 or x == y for x, y in zip(a, b))
    primes = lambda L: [a for a in L if not any(b != a and below(b, a) for b in L)]
    A = primes([a for a in tern if F[a] == 1]); B = primes([a for a in tern if F[a] == 0])
    legal = lambda a, b: [c for c in range(n) if a[c] != 2 and b[c] != 2 and a[c] != b[c]]
    assert all(legal(a, b) for a in A for b in B)
    NI = (1 << d) - 1; leaves = range(NI + 1, 2 * NI + 2)
    top = [0]
    def new():
        top[0] += 1; return top[0]
    alice = {v: new() for v in range(1, NI + 1)}
    ra = {(v, i): new() for v in range(1, NI + 1) for i in range(len(A))}
    cb = {(v, j): new() for v in range(1, NI + 1) for j in range(len(B))}
    reach = {(v, i, j): new() for v in range(1, 2 * NI + 2) for i in range(len(A)) for j in range(len(B))}
    outc = {(l, c): new() for l in leaves for c in range(n)}
    cl = []
    for i in range(len(A)):
        for j in range(len(B)):
            cl.append([reach[1, i, j]])
            for v in range(1, NI + 1):
                r = reach[v, i, j]
                cl += [[-r, -alice[v], -ra[v, i], reach[2 * v + 1, i, j]], [-r, -alice[v], ra[v, i], reach[2 * v, i, j]],
                       [-r, alice[v], -cb[v, j], reach[2 * v + 1, i, j]], [-r, alice[v], cb[v, j], reach[2 * v, i, j]]]
            ok = set(legal(A[i], B[j]))
            for l in leaves:
                for c in range(n):
                    if c not in ok: cl.append([-reach[l, i, j], -outc[l, c]])
    for l in leaves:
        cl.append([outc[l, c] for c in range(n)])
        for c in range(n):
            for c2 in range(c + 1, n): cl.append([-outc[l, c], -outc[l, c2]])
    meta = dict(n=n, weights=sorted(S), d=d, rows=len(A), cols=len(B), vars=top[0], clauses=len(cl))
    if "--cnf" in sys.argv:
        import hashlib
        path = sys.argv[sys.argv.index("--cnf") + 1]
        with open(path, "w") as fh:
            fh.write("p cnf %d %d\n" % (top[0], len(cl)))
            for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
        meta.update(cnf=path, sha256=hashlib.sha256(open(path, "rb").read()).hexdigest()); print(json.dumps(meta)); return
    from pysat.solvers import Solver
    t0 = time.time()
    with Solver(name="cadical153", bootstrap_with=cl) as Sv:
        res = Sv.solve(); model = set(x for x in Sv.get_model() if x > 0) if res else None
    meta.update(sec=round(time.time() - t0, 1), result="SAT" if res else "UNSAT")
    if res:
        for i in range(len(A)):
            for j in range(len(B)):
                v = 1
                while v <= NI:
                    bit = (ra[v, i] in model) if alice[v] in model else (cb[v, j] in model)
                    v = 2 * v + 1 if bit else 2 * v
                c = [c for c in range(n) if outc[v, c] in model][0]
                assert c in legal(A[i], B[j])
        meta["protocol_checked"] = True
    open(out, "a").write(json.dumps(meta) + "\n"); print(json.dumps(meta))
main()
