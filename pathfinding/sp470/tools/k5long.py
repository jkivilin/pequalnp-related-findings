#!/usr/bin/env python3
"""SP470 S3 on K5: one long instance from a stored CNF (out/k5/cnf/NAME.cnf.gz, sha256 checked against results.jsonl).
Usage: k5long.py solve NAME CAP_SEC    native CaDiCaL, binary DRAT proof; SAT -> decode and re-evaluate on all rows; UNSAT -> proof kept for 'check'
       k5long.py check NAME CAP_SEC    drat-trim on the kept proof; plain CNF deleted afterwards, proof deleted only when VERIFIED
Records: out/k5/long/NAME.solve.json, NAME.check.json."""
import sys, os, json, time, subprocess, gzip, shutil, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k5lib as L
from k5run import CADICAL, DRAT, WORK

OUT = os.path.join(WORK, "out", "k5")
LONG = OUT + "/long"


def main():
    cmd, name, cap = sys.argv[1], sys.argv[2], int(sys.argv[3])
    os.makedirs(LONG, exist_ok=True)
    base = [json.loads(l) for l in open(OUT + "/results.jsonl") if json.loads(l)["name"] == name][0]
    cnf, proof, sout = (os.path.join(LONG, name + s) for s in (".cnf", ".drat", ".out"))
    if cmd == "solve":
        h = hashlib.sha256()
        with gzip.open(os.path.join(OUT, "cnf", name + ".cnf.gz"), "rb") as src, open(cnf, "wb") as dst:
            while True:
                b = src.read(1 << 22)
                if not b: break
                dst.write(b); h.update(b)
        assert h.hexdigest() == base["cnf_sha256"], "CNF sha256 mismatch"
        rec = dict(name=name, func=base["func"], mode=base["mode"], depth=base["depth"], cnf_sha256=base["cnf_sha256"], cap_sec=cap,
                   started=time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()))
        t0 = time.time()
        with open(sout, "w") as fh:
            rc = subprocess.run(["timeout", str(cap), CADICAL, "--binary=true", cnf, proof], stdout=fh, stderr=subprocess.STDOUT).returncode
        rec.update(solver_rc=rc, solve_sec=round(time.time() - t0, 1), proof_bytes=os.path.getsize(proof) if os.path.exists(proof) else None)
        TT, n, names = L.func(base["func"])
        vlines, other = [], []
        for line in open(sout): (vlines if line.startswith("v ") else other).append(line)
        with open(os.path.join(LONG, name + ".solve.log"), "w") as fh: fh.writelines(other)
        if rc == 10:
            model = set()
            for line in vlines: model.update(int(x) for x in line.split()[1:] if int(x) > 0)
            with gzip.open(os.path.join(LONG, name + ".model.gz"), "wt") as fh: fh.writelines(vlines)
            T = L.decode(model, n, base["depth"]); S = L.simplify(T, n)
            ok = L.ev_all(T, n) == TT == L.ev_rowwise(T, n) and L.ev_all(S, n) == TT == L.ev_rowwise(S, n)
            rec.update(result="SAT" if ok else "ERROR_DECODE", eval_ok=ok, has_negation=L.has_neg(T, n), formula=L.show(S, names),
                       formula_raw=L.show(T, names), formula_depth=L.depth(S), formula_leaves=L.leaves(S))
        elif rc == 20:
            rec["result"] = "UNSAT"
        elif rc == 124:
            rec["result"] = "TIMEOUT"
        else:
            rec["result"] = "ERROR(rc=%d)" % rc
        os.remove(sout)
        if rc != 20:
            for f in (proof, cnf):
                if os.path.exists(f): os.remove(f)
        rec["finished"] = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
        json.dump(rec, open(os.path.join(LONG, name + ".solve.json"), "w"), indent=1)
        print(json.dumps({k: v for k, v in rec.items() if k != "formula_raw"}))
    elif cmd == "check":
        rec = dict(name=name, cnf_sha256=base["cnf_sha256"], proof_bytes=os.path.getsize(proof), cap_sec=cap,
                   started=time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()))
        t0 = time.time()
        p = subprocess.run(["timeout", str(cap), DRAT, cnf, proof, "-t", str(cap)], capture_output=True, text=True)
        txt = p.stdout + p.stderr
        rec.update(drat_rc=p.returncode, drat_sec=round(time.time() - t0, 1))
        with open(os.path.join(LONG, name + ".drat.log"), "w") as fh: fh.write(txt[-20000:])
        if "s VERIFIED" in txt: rec["drat"] = "VERIFIED"
        elif "s NOT VERIFIED" in txt: rec["drat"] = "NOT VERIFIED"
        elif p.returncode == 124 or "TIMEOUT" in txt.upper(): rec["drat"] = "TIMEOUT"
        else: rec["drat"] = "ERROR(rc=%d)" % p.returncode
        os.remove(cnf)
        if rec["drat"] == "VERIFIED": os.remove(proof)
        rec["finished"] = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
        json.dump(rec, open(os.path.join(LONG, name + ".check.json"), "w"), indent=1)
        print(json.dumps(rec))


if __name__ == "__main__":
    main()
