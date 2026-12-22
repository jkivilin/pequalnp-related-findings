#!/usr/bin/env python3
"""SP421: is there a circuit with r gates over the full binary basis for a NORMAL single-output
function (value 0 on the all-zero input)?  Exact synthesis by SAT, after Kojevnikov-Kulikov-
Yaroslavtsev and Knuth (TAOCP 7.2.2.2). Self-contained (needs python-sat).

Variables: s[i][j,k] gate i reads nodes j < k (nodes 0..n-1 inputs, n+i gate i); f[i][1..3] the
gate's values on operand pairs 01, 10, 11 (00 gives 0: normal gates, sound because the target
is normal); x[i][t] the value of gate i on row t = 1..2^n - 1.
Symmetry breaking, all sound for an optimal circuit of a normal function:
  (1) the last gate is the output and every other gate feeds a later gate;
  (2) no gate is constant or a projection (five operations remain);
  (3) co-lexicographic order: if gate i+1 does not read gate i, then (j,k)_i <= (j',k')_(i+1);
  (4) only with --sym (target invariant under all input permutations): input v+1 is not
      read before input v has been read (by an earlier gate or as the other operand).
  With --strong, for MINIMUM circuits (so only an UNSAT at size r for a target of size > r,
  or a SAT at the minimum size, is meaningful):
  (5) no gate is identically 0 or equal to an input; (6) gate functions are pairwise
  distinct; (7) no gate reads a node j together with a gate that itself reads j.
Usage: b2sat.py FUNC N R UNUSED OUT.jsonl [--sym] [--proof FILE.drup]   (limit time with timeout(1))
       FUNC: mod3:R | thr:T | par | tt:HEX
       --fix i:j:k:op,...  fixes gate i to read nodes j < k with operation op (a case split)
       --cnf FILE          writes the instance in DIMACS before solving; its sha256 goes in the record
       --nosolve           with --cnf: write the instance, print its sha256, do not solve
       --coverage CUBES DEPTH PREFIX   does not solve the instance: writes PREFIX.cnf = the clauses
                           of the instance that mention only the first DEPTH gates' selection and
                           operation variables, plus one clause per line of CUBES forbidding that
                           case; UNSAT means the cases cover everything the rules allow
                           (PREFIX.drup is written; --sym as for the cases)
A model is decoded and re-evaluated on all rows.
"""
import hashlib, itertools, json, sys, threading, time
from pysat.solvers import Solver

def target(func, n):
    wt = lambda t: bin(t).count("1")
    if func.startswith("mod3:"):
        r = int(func[5:]); return [1 if wt(t) % 3 == r else 0 for t in range(1 << n)]
    if func.startswith("thr:"):
        k = int(func[4:]); return [1 if wt(t) >= k else 0 for t in range(1 << n)]
    if func == "par": return [wt(t) & 1 for t in range(1 << n)]
    if func.startswith("tt:"):
        v = int(func[3:], 16); return [(v >> t) & 1 for t in range(1 << n)]
    raise SystemExit("unknown function")

def encode(tab, n, r, sym, strong=False):
    assert tab[0] == 0, "target must be normal"
    R = 1 << n
    top = [0]
    def new():
        top[0] += 1; return top[0]
    pairs = [[(j, k) for k in range(n + i) for j in range(k)] for i in range(r)]
    s = [{p: new() for p in pairs[i]} for i in range(r)]
    f = [[None] + [new() for _ in range(3)] for i in range(r)]      # index 1: (0,1), 2: (1,0), 3: (1,1)
    x = [[None] + [new() for _ in range(1, R)] for i in range(r)]
    cl = []
    def val(node, t):
        """literal or constant for the value of a node on row t"""
        if node < n: return bool((t >> node) & 1)
        return x[node - n][t]
    for i in range(r):
        cl.append([s[i][p] for p in pairs[i]])
        ps = pairs[i]
        for a in range(len(ps)):
            for b in range(a + 1, len(ps)): cl.append([-s[i][ps[a]], -s[i][ps[b]]])
        # (2) proper operations: not 000, not projections x (0,1,1) / y (1,0,1) in (f01, f10, f11)
        f1, f2, f3 = f[i][1], f[i][2], f[i][3]
        cl += [[f1, f2, f3], [f1, -f2, -f3], [-f1, f2, -f3]]
        for (j, k) in ps:
            sv = s[i][(j, k)]
            for t in range(1, R):
                vj, vk = val(j, t), val(k, t)
                for b in (0, 1):
                    for c in (0, 1):
                        base = [-sv]
                        ok = True
                        for v, want in ((vj, b), (vk, c)):
                            if isinstance(v, bool):
                                if int(v) != want: ok = False
                            else:
                                base.append(-v if want else v)
                        if not ok: continue
                        xi = x[i][t]
                        if b == 0 and c == 0:
                            cl.append(base + [-xi])
                        else:
                            fv = f[i][2 * b + c]
                            cl.append(base + [-xi, fv]); cl.append(base + [xi, -fv])
    for t in range(1, R):
        cl.append([x[r - 1][t] if tab[t] else -x[r - 1][t]])
    # (1) every gate but the last feeds a later gate
    for i in range(r - 1):
        cl.append([s[h][p] for h in range(i + 1, r) for p in pairs[h] if n + i in p])
    # (3) co-lexicographic order of operand pairs of consecutive independent gates
    for i in range(r - 1):
        for (j, k) in pairs[i]:
            for (j2, k2) in pairs[i + 1]:
                if n + i in (j2, k2): continue
                if (k2, j2) < (k, j): cl.append([-s[i][(j, k)], -s[i + 1][(j2, k2)]])
    # (4) inputs are first read in order
    if sym:
        for v in range(1, n):
            for i in range(r):
                for (j, k) in pairs[i]:
                    if v not in (j, k) or v - 1 in (j, k): continue
                    cl.append([-s[i][(j, k)]] + [s[h][p] for h in range(i) for p in pairs[h] if v - 1 in p])
    if strong:
        # (5) no gate is identically 0, and no gate equals an input
        for i in range(r):
            cl.append([x[i][t] for t in range(1, R)])
            for v in range(n):
                cl.append([(-x[i][t] if (t >> v) & 1 else x[i][t]) for t in range(1, R)])
        # (6) gate functions are pairwise distinct
        for i in range(r):
            for h in range(i + 1, r):
                ds = []
                for t in range(1, R):
                    d = new(); ds.append(d)
                    cl += [[-d, x[i][t], x[h][t]], [-d, -x[i][t], -x[h][t]]]
                cl.append(ds)
        # (7) no gate reads a node together with a gate that itself reads that node
        for i in range(r):
            for (j, k) in pairs[i]:
                if k < n: continue
                for p2 in pairs[k - n]:
                    if j in p2: cl.append([-s[i][(j, k)], -s[k - n][p2]])
    return top[0], cl, (pairs, s, f)

def main():
    args = sys.argv[1:]
    sym = "--sym" in args
    proof = args[args.index("--proof") + 1] if "--proof" in args else None
    func, n, r, cap, out = args[0], int(args[1]), int(args[2]), float(args[3]), args[4]
    tab = target(func, n)
    strong = "--strong" in args
    nv, cl, (pairs, s, f) = encode(tab, n, r, sym, strong)
    if "--coverage" in args:
        k0 = args.index("--coverage"); cubes, depth, prefix = args[k0 + 1], int(args[k0 + 2]), args[k0 + 3]
        own = set()
        for i in range(depth):
            own |= set(s[i].values()) | set(f[i][1:])
        sub = [c for c in cl if all(abs(l) in own for l in c)]
        ncase = 0
        for line in open(cubes):
            line = line.strip()
            if not line: continue
            blk = []
            for item in line.split(","):
                i, j, k, op = map(int, item.split(":"))
                assert i < depth
                blk.append(-s[i][(j, k)])
                for idx in (1, 2, 3): blk.append(-f[i][idx] if (op >> idx) & 1 else f[i][idx])
            sub.append(blk); ncase += 1
        text = f"p cnf {nv} {len(sub)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in sub)
        open(prefix + ".cnf", "w").write(text)
        with Solver(name="cadical195", bootstrap_with=sub, with_proof=True) as S:
            res = S.solve()
            if not res: open(prefix + ".drup", "w").write("\n".join(S.get_proof()) + "\n")
        print(json.dumps(dict(func=func, n=n, r=r, sym=sym, depth=depth, cases=ncase, clauses=len(sub),
                              result="UNSAT (cases cover)" if not res else "SAT (a case is MISSING)",
                              cnf_sha256=hashlib.sha256(text.encode()).hexdigest())))
        sys.exit(0 if not res else 3)
    fix = args[args.index("--fix") + 1] if "--fix" in args else ""
    for item in filter(None, fix.split(",")):
        i, j, k, op = map(int, item.split(":"))
        cl.append([s[i][(j, k)]])
        for idx in (1, 2, 3): cl.append([f[i][idx] if (op >> idx) & 1 else -f[i][idx]])
    cnf_sha = None
    if "--cnf" in args:
        text = f"p cnf {nv} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
        open(args[args.index("--cnf") + 1], "w").write(text)
        cnf_sha = hashlib.sha256(text.encode()).hexdigest()
        if "--nosolve" in args:
            print(json.dumps(dict(func=func, n=n, r=r, sym=sym, fix=fix, cnf=args[args.index("--cnf") + 1], cnf_sha256=cnf_sha)))
            return
    t0 = time.time()
    kw = dict(name="cadical195", bootstrap_with=cl)
    if proof: kw["with_proof"] = True
    with Solver(**kw) as S:
        # the CaDiCaL binding ignores interrupt(): time limits are imposed from outside (timeout)
        res = S.solve()
        rec = dict(func=func, n=n, r=r, sym=sym, strong=strong, fix=fix, cnf_sha256=cnf_sha, vars=nv, clauses=len(cl), sec=round(time.time() - t0, 1))
        if res is None: rec["result"] = "open"
        elif not res:
            rec["result"] = "UNSAT"
            if proof:
                pr = S.get_proof()
                with open(proof, "w") as fh: fh.write("\n".join(pr) + "\n")
                with open(proof.rsplit(".", 1)[0] + ".cnf", "w") as fh:
                    fh.write(f"p cnf {nv} {len(cl)}\n")
                    for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
                rec["proof_lines"] = len(pr)
        else:
            mod = set(v for v in S.get_model() if v > 0)
            gates = []
            for i in range(r):
                (j, k) = next(p for p in pairs[i] if s[i][p] in mod)
                op = sum((1 << (2 * b + c)) for b in (0, 1) for c in (0, 1) if (b or c) and f[i][2 * b + c] in mod)
                gates.append((j, k, op))
            for t in range(1 << n):
                v = [(t >> a) & 1 for a in range(n)]
                for (j, k, op) in gates: v.append((op >> (2 * v[j] + v[k])) & 1)
                assert v[-1] == tab[t], "decoded circuit wrong"
            rec.update(result="SAT", gates=gates)
    with open(out, "a") as fh: fh.write(json.dumps(rec) + "\n")
    print({k: v for k, v in rec.items() if k != "gates"}, flush=True)

if __name__ == "__main__":
    main()
