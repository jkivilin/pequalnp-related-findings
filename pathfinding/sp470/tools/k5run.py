#!/usr/bin/env python3
"""SP470 S3 on K5: sequential driver. Usage: k5run.py JOBFILE [OUTDIR]
JOBFILE lines: NAME FUNC MODE DEPTH   (MODE mono | dm; FUNC as in k5lib.func). Lines starting with # are ignored.
Per instance: write the CNF, run native CaDiCaL (timeout 3600, binary DRAT proof); SAT -> decode and re-evaluate on all rows (two evaluators);
UNSAT -> drat-trim (timeout 7200). The CNF is kept gzipped in OUTDIR/cnf, the proof is deleted. One JSON line per instance in OUTDIR/results.jsonl.
Instances already in results.jsonl, or implied by recorded results of the same function (mono SAT at d => SAT at >= d and dm SAT at >= d;
dm UNSAT at d => UNSAT at <= d for both modes; mono UNSAT at d => mono UNSAT at <= d), are skipped."""
import sys, os, json, time, subprocess, gzip, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k5lib as L

WORK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(WORK)
CADICAL = ROOT + "/ext/cadical/build/cadical"
DRAT = ROOT + "/ext/drat-trim/drat-trim"
SOLVE_CAP, CHECK_CAP = 3600, 7200


def memavail_gb():
    for line in open("/proc/meminfo"):
        if line.startswith("MemAvailable:"): return int(line.split()[1]) / 2 ** 20
    return 0.0


def load(res_path):
    if not os.path.exists(res_path): return []
    return [json.loads(l) for l in open(res_path) if l.strip()]


def implied(recs, fn, mode, d):
    for r in recs:
        if r["func"] != fn or r["result"] not in ("SAT", "UNSAT"): continue
        rm, rd = r["mode"], r["depth"]
        if r["result"] == "SAT" and rd <= d and (rm == mode or rm == "mono"): return "SAT (implied by %s %s d%d)" % (r["name"], rm, rd)
        if r["result"] == "UNSAT" and rd >= d and (rm == mode or rm == "dm"): return "UNSAT (implied by %s %s d%d)" % (r["name"], rm, rd)
    return None


def run_instance(name, fn, mode, D, out):
    TT, n, names = L.func(fn)
    mono = mode == "mono"
    tmp = os.path.join(out, "tmp"); os.makedirs(tmp, exist_ok=True)
    os.makedirs(os.path.join(out, "cnf"), exist_ok=True); os.makedirs(os.path.join(out, "logs"), exist_ok=True)
    cnf, proof, sout = (os.path.join(tmp, name + s) for s in (".cnf", ".drat", ".out"))
    rec = dict(name=name, func=fn, n=n, mode=mode, depth=D, tt=format(TT, "0%dx" % ((1 << n) // 4)))
    t0 = time.time()
    nv, nc, sha = L.write_cnf(TT, n, D, mono, cnf)
    rec.update(nvars=nv, nclauses=nc, cnf_sha256=sha, gen_sec=round(time.time() - t0, 1))
    t0 = time.time()
    with open(sout, "w") as fh:
        rc = subprocess.run(["timeout", str(SOLVE_CAP), CADICAL, "--binary=true", cnf, proof], stdout=fh, stderr=subprocess.STDOUT).returncode
    rec.update(solver_rc=rc, solve_sec=round(time.time() - t0, 1))
    rec["proof_bytes"] = os.path.getsize(proof) if os.path.exists(proof) else None
    vlines, other = [], []
    for line in open(sout):
        (vlines if line.startswith("v ") else other).append(line)
    with open(os.path.join(out, "logs", name + ".solve.log"), "w") as fh: fh.writelines(other)
    if rc == 10:
        model = set()
        for line in vlines:
            model.update(int(x) for x in line.split()[1:] if int(x) > 0)
        with gzip.open(os.path.join(out, "logs", name + ".model.gz"), "wt") as fh: fh.writelines(vlines)
        T = L.decode(model, n, D)
        S = L.simplify(T, n)
        ok = L.ev_all(T, n) == TT and L.ev_rowwise(T, n) == TT and L.ev_all(S, n) == TT and L.ev_rowwise(S, n) == TT
        neg = L.has_neg(T, n)
        rec.update(result="SAT", eval_ok=ok, has_negation=neg, formula_raw=L.show(T, names), formula=L.show(S, names),
                   formula_depth=L.depth(S), formula_leaves=L.leaves(S))
        if not ok or (mono and neg): rec["result"] = "ERROR_DECODE"
    elif rc == 20:
        rec["result"] = "UNSAT"
        t0 = time.time()
        p = subprocess.run(["timeout", str(CHECK_CAP), DRAT, cnf, proof, "-t", str(CHECK_CAP)], capture_output=True, text=True)
        rec.update(drat_rc=p.returncode, drat_sec=round(time.time() - t0, 1))
        txt = p.stdout + p.stderr
        with open(os.path.join(out, "logs", name + ".drat.log"), "w") as fh: fh.write(txt[-20000:])
        if "s VERIFIED" in txt: rec["drat"] = "VERIFIED"
        elif "s NOT VERIFIED" in txt: rec["drat"] = "NOT VERIFIED"
        elif p.returncode == 124 or "TIMEOUT" in txt.upper(): rec["drat"] = "TIMEOUT"
        else: rec["drat"] = "ERROR(rc=%d)" % p.returncode
    elif rc == 124:
        rec["result"] = "TIMEOUT"
    else:
        rec["result"] = "ERROR(rc=%d)" % rc
    for f in (proof, sout):
        if os.path.exists(f): os.remove(f)
    with open(cnf, "rb") as src, gzip.GzipFile(os.path.join(out, "cnf", name + ".cnf.gz"), "wb", mtime=0) as dst:
        shutil.copyfileobj(src, dst, 1 << 22)
    os.remove(cnf)
    return rec


def main():
    jobfile = sys.argv[1]
    out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(WORK, "out", "k5")
    os.makedirs(out, exist_ok=True)
    res_path = os.path.join(out, "results.jsonl")
    for line in open(jobfile):
        parts = line.split()
        if not parts or parts[0].startswith("#"): continue
        name, fn, mode, D = parts[0], parts[1], parts[2], int(parts[3])
        recs = load(res_path)
        if any(r["name"] == name for r in recs):
            continue
        why = implied(recs, fn, mode, D)
        if why:
            print(time.strftime("%H:%M:%S"), name, "skip:", why, flush=True); continue
        while memavail_gb() < 12:
            print(time.strftime("%H:%M:%S"), "MemAvailable %.1f GB < 12, waiting" % memavail_gb(), flush=True); time.sleep(60)
        print(time.strftime("%H:%M:%S"), name, "start", flush=True)
        rec = run_instance(name, fn, mode, D, out)
        rec["finished"] = time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())
        with open(res_path, "a") as fh: fh.write(json.dumps(rec) + "\n")
        print(time.strftime("%H:%M:%S"), name, rec["result"], "solve %.0fs" % rec["solve_sec"], rec.get("drat", ""), rec.get("drat_sec", ""), flush=True)


if __name__ == "__main__":
    main()
