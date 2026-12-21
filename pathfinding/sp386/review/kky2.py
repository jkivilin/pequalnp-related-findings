"""Independent AIG-with-free-inversion exact check: Knuth/KKY-style encoding, normal gates
(value 0 at row 0) whose 2-input table has odd weight (AND with input/output polarity, OR).
Usage: kky.py JOIN.json OUT.jsonl SOLVER PROCS"""
import itertools, json, sys, time
import multiprocessing as mp
from pysat.formula import IDPool
from pysat.solvers import Solver

FULL = 0xFFFF
IN = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]


def sat(table, k, solver):
    if table & 1:
        table ^= FULL
    P = IDPool()
    cl = []
    N = 4 + k

    def xv(i, r):
        if i < 4:
            return bool(IN[i] >> r & 1)
        if r == 0:
            return False
        return P.id(("x", i, r))

    def L(v, val):  # literal "v == val"
        if isinstance(v, bool):
            return v == val
        return v if val else -v

    def add(c):
        o = []
        for p in c:
            if p is True:
                return
            if p is False:
                continue
            o.append(p)
        cl.append(o)

    for i in range(4, N):
        f = {(b, c): P.id(("f", i, b, c)) for b, c in ((0, 1), (1, 0), (1, 1))}
        f01, f10, f11 = f[0, 1], f[1, 0], f[1, 1]
        cl += [[f01, f10, f11], [-f01, -f10, f11], [-f01, -f11, f10], [-f10, -f11, f01]]
        sels = []
        for j, kk in itertools.combinations(range(i), 2):
            s = P.id(("s", i, j, kk)); sels.append(s)
            for r in range(1, 16):
                for b in (0, 1):
                    for c in (0, 1):
                        for a in (0, 1):
                            fb = False if (b, c) == (0, 0) else (f[b, c] if a else -f[b, c])
                            if (b, c) == (0, 0):
                                fb = (a == 0)
                            add([-s, L(xv(j, r), not b), L(xv(kk, r), not c), L(xv(i, r), not a), fb])
        cl.append(sels)
        for x, y in itertools.combinations(sels, 2):
            cl.append([-x, -y])
    for r in range(1, 16):
        add([L(xv(N - 1, r), bool(table >> r & 1))])
    for i in range(4, N - 1):  # every gate used by a later gate
        cl.append([P.id(("s", h, j, kk)) for h in range(i + 1, N) for j, kk in itertools.combinations(range(h), 2) if i in (j, kk)])
    for i in range(4, N - 1):  # colex order of adjacent independent gates
        for j, kk in itertools.combinations(range(i), 2):
            for j2, k2 in itertools.combinations(range(i + 1), 2):
                if i not in (j2, k2) and (k2, j2) < (kk, j):
                    cl.append([-P.id(("s", i, j, kk)), -P.id(("s", i + 1, j2, k2))])
    with Solver(name=solver, bootstrap_with=cl) as S:
        return S.solve()


def job(arg):
    t, A, solver = arg
    t0 = time.time()
    lo = sat(t, A - 1, solver)
    hi = sat(t, A, solver)
    return {"rep": t, "A": A, "sat_at_A_minus_1": lo, "sat_at_A": hi, "sec": round(time.time() - t0, 1)}


def main():
    j = json.load(open(sys.argv[1]))
    import importlib.util
    spec = importlib.util.spec_from_file_location("join", "../tools/join.py")
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    reps = {}
    for k, v in j.items():
        t = int(k)
        if v["andor"] >= int(sys.argv[5]):
            reps.setdefault(m.npn(t), v["andor"])
    jobs = sorted(((t, A, sys.argv[3]) for t, A in reps.items()), key=lambda x: x[1])
    print(len(jobs), "NPN classes", flush=True)
    with mp.Pool(int(sys.argv[4])) as pool, open(sys.argv[2], "w") as out:
        for r in pool.imap_unordered(job, jobs):
            out.write(json.dumps(r) + "\n"); out.flush()


if __name__ == "__main__":
    if sys.argv[1] == "hard":
        t, k, solver = int(sys.argv[2], 0), int(sys.argv[3]), sys.argv[4]
        t0 = time.time(); print(hex(t), k, solver, sat(t, k, solver), round(time.time() - t0, 1), flush=True)
    elif sys.argv[1] == "test":
        for name, t, A in (("xor2", 0x6666, 3), ("mux", 0xE4E4, 3), ("maj3", 0xE8E8, 4), ("xor3", 0x9696, 6), ("and4", 0x8000, 3)):
            print(name, A, sat(t, A - 1, "cadical195"), sat(t, A, "cadical195"))
    else:
        main()
