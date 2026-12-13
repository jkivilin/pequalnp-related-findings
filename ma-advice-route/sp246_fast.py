#!/usr/bin/env python3
"""Side project 246: C-accelerated version of the circuit search in sp246_circ.py (same normal form, same pruning,
same checks), for k = 5 and k = 6.  Self-contained: the C kernel is embedded below, compiled with gcc into a scratch
directory and run as parallel workers (split on the first gate).  Run: python3 -I sp246_fast.py JOB...
Jobs: k3, k4 (cross-check against the pure-Python counts), k5, k5x (l = 7), k6.

Checks per complete circuit with l gates on k inputs, e = l - k + 1:
 (16) even total parity => W = #{i : m_i = 1} <= max(e+2, 2e); case-B lemma (all inputs essential, no marked
      fan-out-one input enters an XOR first gate => W <= 2e).
 (15) selector z with both slices odd (<=> m_z = 1 and even parity): t = #marked data inputs <= 3e+1 and
      #marked fan-out-one data inputs <= 2e+1.
 (19) odd parity on the full cube and on every cube of a covering family => 2l >= 3k - 2.
 (12) odd total parity: every restriction to t free variables has complexity <= l_min - (k - t)."""
import itertools
import os
import subprocess
import sys
import tempfile
import time

CSRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int K, L, P = 1, WK = 0, allin = 1, mode = 0; /* mode 0 search, 1 table */
static u64 MASK, inp[8], tt[24];
static int fan[24], ga[16], gb[16], gop[16];
static long long topc = 0;
static long long cnt, even_, maxW = -1, viol16, sel, maxt, maxpriv, viol15, caseB, caseBmaxW, violB;
static u64 maxWf; static int maxWg[16][3];
static int nfam = 0, famsz[8]; static u64 fam[8][128]; static long long sat[8]; static int satdone[8];
static u64 satf[8]; static int satg[8][16][3];
static int do_restrict = 0; static uint8_t *bm; static int16_t *ctab[6];
static int nres = 0, rest[1024], resi[1024][32];
static long long rnew, rpairs, rviol, rtight; static int rworst = -999;
static signed char *tab; /* table mode: min l per function */

static void restrict_check(u64 f) {
  rnew++;
  for (int r = 0; r < nres; r++) {
    int t = rest[r]; unsigned h = 0;
    for (int y = 0; y < (1 << t); y++) h |= (unsigned)((f >> resi[r][y]) & 1) << y;
    int c = ctab[t][h];
    int slack = c - (L - (K - t));
    if (slack > rworst) rworst = slack;
    if (slack > 0) rviol++;
    if (slack == 0) rtight++;
    rpairs++;
  }
}

static void visit(void) {
  cnt++;
  u64 f = tt[K + L - 1];
  if (mode == 1) { if (tab[f] < 0) tab[f] = (signed char)L; return; }
  int e = L - K + 1;
  if (__builtin_popcountll(f) & 1) {
    for (int q = 0; q < nfam; q++) {
      int ok = 1;
      for (int c = 0; c < famsz[q]; c++) if (!(__builtin_popcountll(f & fam[q][c]) & 1)) { ok = 0; break; }
      if (ok) { sat[q]++; if (!satdone[q]) { satdone[q] = 1; satf[q] = f;
        for (int g = 0; g < L; g++) { satg[q][g][0] = ga[g]; satg[q][g][1] = gb[g]; satg[q][g][2] = gop[g]; } } }
    }
    if (do_restrict) {
      u64 idx = f >> 1;
      if (!((bm[idx >> 3] >> (idx & 7)) & 1)) { bm[idx >> 3] |= (uint8_t)(1u << (idx & 7)); restrict_check(f); }
    }
    return;
  }
  even_++;
  int mom[8], W = 0;
  for (int i = 0; i < K; i++) { mom[i] = __builtin_popcountll(f & inp[i]) & 1; W += mom[i]; }
  if (W > maxW) { maxW = W; maxWf = f;
    for (int g = 0; g < L; g++) { maxWg[g][0] = ga[g]; maxWg[g][1] = gb[g]; maxWg[g][2] = gop[g]; } }
  int bound = (e + 2 > 2 * e) ? e + 2 : 2 * e;
  if (W > bound) viol16++;
  for (int z = 0; z < K; z++) if (mom[z]) {
    sel++;
    int t = W - 1, priv = 0;
    for (int i = 0; i < K; i++) if (i != z && mom[i] && fan[i] == 1) priv++;
    if (t > maxt) maxt = t;
    if (priv > maxpriv) maxpriv = priv;
    if (t > 3 * e + 1 || priv > 2 * e + 1) viol15++;
  }
  if (W >= 2) {
    for (int i = 0; i < K; i++) {
      int s = 1 << i;
      if (((f & inp[i]) >> s) == (f & ~inp[i] & MASK)) return;
    }
    for (int i = 0; i < K; i++) if (mom[i] && fan[i] == 1) {
      for (int g = 0; g < L; g++) if (ga[g] == i || gb[g] == i) { if (gop[g] == 4) return; break; }
    }
    caseB++;
    if (W > caseBmaxW) caseBmaxW = W;
    if (W > 2 * e) violB++;
  }
}

static void rec(int m, int d) {
  int n = K + m, R = L - m;
  if (R == 0) { visit(); return; }
  int cmin = d - R + 1;
  int last = m > 0 ? n - 1 : -1;
  u64 lt = m > 0 ? tt[last] : 0;
  for (int bi = 1; bi < n; bi++) {
    u64 tb = tt[bi];
    int db = (fan[bi] == 0 && (bi >= K || allin)) ? 1 : 0;
    int adj = (bi == last);
    for (int ai = 0; ai < bi; ai++) {
      int da = (fan[ai] == 0 && (ai >= K || allin)) ? 1 : 0;
      int c = da + db;
      if (c < cmin) continue;
      u64 ta = tt[ai];
      u64 cand[5] = { ta & tb, ta & ~tb & MASK, ~ta & tb & MASK, ta | tb, ta ^ tb };
      for (int op = 0; op < 5; op++) {
        u64 t = cand[op];
        if (t == 0) continue;
        if (m > 0 && !adj && t <= lt) continue;
        int dup = 0;
        for (int q = 0; q < n; q++) if (tt[q] == t) { dup = 1; break; }
        if (dup) continue;
        if (m == 0) { long long c0 = topc++; if (c0 % P != WK) continue; }
        tt[n] = t; fan[ai]++; fan[bi]++; ga[m] = ai; gb[m] = bi; gop[m] = op;
        rec(m + 1, d + 1 - c);
        fan[ai]--; fan[bi]--;
      }
    }
  }
}

int main(int argc, char **argv) {
  /* argv: K lmin lmax P W mode allin restrictfile|- nfam then per family: count masks(hex)... */
  int a = 1;
  K = atoi(argv[a++]); int lmin = atoi(argv[a++]), lmax = atoi(argv[a++]);
  P = atoi(argv[a++]); WK = atoi(argv[a++]); mode = atoi(argv[a++]); allin = atoi(argv[a++]);
  char *rf = argv[a++];
  nfam = atoi(argv[a++]);
  for (int q = 0; q < nfam; q++) { famsz[q] = atoi(argv[a++]); for (int c = 0; c < famsz[q]; c++) fam[q][c] = strtoull(argv[a++], 0, 16); }
  int N = 1 << K;
  MASK = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
  for (int i = 0; i < K; i++) { inp[i] = 0; for (int x = 0; x < N; x++) if ((x >> i) & 1) inp[i] |= 1ULL << x; tt[i] = inp[i]; }
  if (mode == 1) { tab = malloc((size_t)1 << N); memset(tab, -1, (size_t)1 << N); }
  if (strcmp(rf, "-") != 0) {
    do_restrict = 1;
    FILE *fp = fopen(rf, "rb");
    for (int t = 1; t < K; t++) { size_t sz = (size_t)1 << (1 << t); ctab[t] = malloc(sz * 2); if (fread(ctab[t], 2, sz, fp) != sz) { fprintf(stderr, "ctab\n"); return 1; } }
    fclose(fp);
    bm = calloc(((size_t)1 << (N - 1)) / 8 + 1, 1);
    for (int t = 1; t < K; t++) for (int G = 0; G < (1 << K); G++) if (__builtin_popcount(G) == K - t)
      for (int rho = 0; rho < (1 << (K - t)); rho++) {
        int base = 0, p = 0, fr[8], nf = 0;
        for (int i = 0; i < K; i++) { if ((G >> i) & 1) { if ((rho >> p) & 1) base |= 1 << i; p++; } else fr[nf++] = i; }
        rest[nres] = t;
        for (int y = 0; y < (1 << t); y++) { int x = base; for (int q = 0; q < t; q++) if ((y >> q) & 1) x |= 1 << fr[q]; resi[nres][y] = x; }
        nres++;
      }
  }
  for (L = lmin; L <= lmax; L++) {
    cnt = even_ = viol16 = sel = maxt = maxpriv = viol15 = caseB = caseBmaxW = violB = 0; maxW = -1;
    rnew = rpairs = rviol = rtight = 0; rworst = -999;
    for (int q = 0; q < nfam; q++) { sat[q] = 0; satdone[q] = 0; }
    topc = 0;
    for (int i = 0; i < K + 16; i++) fan[i] = 0;
    rec(0, allin ? K : 0);
    printf("STAT l=%d cnt=%lld even=%lld maxW=%lld viol16=%lld sel=%lld maxt=%lld maxpriv=%lld viol15=%lld caseB=%lld caseBmaxW=%lld violB=%lld rnew=%lld rpairs=%lld rviol=%lld rtight=%lld rworst=%d",
           L, cnt, even_, maxW, viol16, sel, maxt, maxpriv, viol15, caseB, caseBmaxW, violB, rnew, rpairs, rviol, rtight, rworst);
    for (int q = 0; q < nfam; q++) printf(" sat%d=%lld", q, sat[q]);
    printf("\n");
    if (maxW >= 0) { printf("MAXW l=%d W=%lld f=%llx g=", L, maxW, (unsigned long long)maxWf); for (int g = 0; g < L; g++) printf("%d,%d,%d;", maxWg[g][0], maxWg[g][1], maxWg[g][2]); printf("\n"); }
    for (int q = 0; q < nfam; q++) if (satdone[q]) { printf("SAT l=%d fam=%d f=%llx g=", L, q, (unsigned long long)satf[q]); for (int g = 0; g < L; g++) printf("%d,%d,%d;", satg[q][g][0], satg[q][g][1], satg[q][g][2]); printf("\n"); }
    fflush(stdout);
  }
  if (mode == 1) for (u64 f = 0; f < (1ULL << N); f++) if (tab[f] >= 0) printf("TAB %llx %d\n", (unsigned long long)f, tab[f]);
  return 0;
}
"""

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg, flush=True)
    return cond


SCR = os.environ.get("SP246_SCRATCH") or tempfile.mkdtemp(prefix="sp246_")
BIN = os.path.join(SCR, "sp246_kernel")


def build():
    src = os.path.join(SCR, "sp246_kernel.c")
    with open(src, "w") as fh:
        fh.write(CSRC)
    subprocess.run(["gcc", "-O2", "-march=native", "-o", BIN, src], check=True)


def run_kernel(k, lmin, lmax, P, mode=0, allin=1, rfile="-", fams=()):
    args = [str(k), str(lmin), str(lmax), str(P), None, str(mode), str(allin), rfile, str(len(fams))]
    for cubes in fams:
        args.append(str(len(cubes)))
        args += [f"{c:x}" for c in cubes]
    procs = []
    for w in range(P):
        a = list(args)
        a[4] = str(w)
        procs.append(subprocess.Popen([BIN] + a, stdout=subprocess.PIPE, text=True))
    outs = [p.communicate()[0] for p in procs]
    for p in procs:
        check(p.returncode == 0, "kernel exit")
    return outs


def parse_stats(outs):
    per_l = {}
    extra = {}
    for out in outs:
        for line in out.splitlines():
            if line.startswith("STAT"):
                kv = dict(x.split("=") for x in line.split()[1:])
                l = int(kv.pop("l"))
                acc = per_l.setdefault(l, {})
                for key, v in kv.items():
                    v = int(v)
                    if key.startswith("max") or key in ("caseBmaxW", "rworst"):
                        acc[key] = max(acc.get(key, -999), v)
                    else:
                        acc[key] = acc.get(key, 0) + v
            elif line.startswith("MAXW"):
                key = "MAXW " + line.split()[1]
                W = int(line.split()[2][2:])
                if key not in extra or W > int(extra[key].split()[2][2:]):
                    extra[key] = line
            elif line.startswith("SAT"):
                extra.setdefault("SAT " + line.split()[1] + line.split()[2], line)
    return per_l, extra


def inputs_tt(k):
    N = 1 << k
    return [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(k)]


def cube_tt(k, G, b):
    inp = inputs_tt(k)
    M = (1 << (1 << k)) - 1
    t = M
    for i in G:
        t &= inp[i] if b else M ^ inp[i]
    return t


def covering_ok(k, fam):
    for i, j, u in itertools.permutations(range(k), 3):
        for b in (0, 1):
            if not any(bb == b and i in G and j not in G and u not in G for (G, bb) in fam):
                return False
    return True


def gf2_rank(vecs):
    rows = list(vecs)
    rank = 0
    while rows:
        p = max(rows)
        rows.remove(p)
        if p == 0:
            continue
        rank += 1
        hb = p.bit_length() - 1
        rows = [r ^ p if (r >> hb) & 1 else r for r in rows]
    return rank


def consistent_odd(vecs):
    """are the tests 'odd parity on each vector' simultaneously satisfiable over GF(2)?"""
    piv = []
    for v in vecs:
        r = 1
        for pv, pr in piv:
            if (v ^ pv) < v:
                v ^= pv
                r ^= pr
        if v:
            piv.append((v, r))
            piv.sort(reverse=True)
        elif r:
            return False
    return True


def design_family6():
    trip = list(itertools.combinations(range(6), 3))
    for blocks in itertools.combinations(range(20), 10):
        cnt = {}
        for bi in blocks:
            for pr in itertools.combinations(trip[bi], 2):
                cnt[pr] = cnt.get(pr, 0) + 1
        if len(cnt) == 15 and all(v == 2 for v in cnt.values()):
            return [(tuple(i for i in range(6) if i not in F), 0 if bi in blocks else 1) for bi, F in enumerate(trip)]
    return None


def families(k):
    fams = {}
    fams["single@0+co-pair@1"] = [((i,), 0) for i in range(k)] + \
        [(tuple(sorted(set(range(k)) - set(p))), 1) for p in itertools.combinations(range(k), 2)]
    fams["single@1+co-pair@0"] = [((i,), 1) for i in range(k)] + \
        [(tuple(sorted(set(range(k)) - set(p))), 0) for p in itertools.combinations(range(k), 2)]
    if k == 6:
        fams["half-size 2-(6,3,2) design"] = design_family6()
    if k in (5, 6):
        fams["all half-cubes, both b"] = [(tuple(i for i in range(k) if i not in F), b)
                                          for F in itertools.combinations(range(k), k // 2) for b in (0, 1)]
    return fams


# ---- (12) complexity tables ----
def essential(f, k):
    inp = inputs_tt(k)
    M = (1 << (1 << k)) - 1
    return [i for i in range(k) if ((f & inp[i]) >> (1 << i)) != (f & (M ^ inp[i]))]


def project(f, D):
    g = 0
    for y in range(1 << len(D)):
        x = 0
        for p, i in enumerate(D):
            if (y >> p) & 1:
                x |= 1 << i
        g |= ((f >> x) & 1) << y
    return g


def make_ctab(path, tmax):
    CN = {0: {0: 0}, 1: {0b10: 0}}
    lmax = {2: 3, 3: 6, 4: 5}
    for m in range(2, tmax + 1):
        outs = run_kernel(m, m - 1, lmax[m], 1, mode=1)
        CN[m] = {}
        for line in outs[0].splitlines():
            if line.startswith("TAB"):
                _, f, l = line.split()
                CN[m][int(f, 16)] = int(l)
    ess3 = [h for h in range(0, 256, 2) if len(essential(h, 3)) == 3]
    check(all(h in CN[3] for h in ess3), "all essential 3-var functions have size <= 6")
    print(f"complexity tables: m=2 {len(CN[2])}, m=3 {len(CN[3])} (max {max(CN[3].values())}), "
          f"m=4 {len(CN.get(4, {}))} functions with size <= 5", flush=True)
    import struct
    with open(path, "wb") as fh:
        for t in range(1, tmax + 1):
            Mt = (1 << (1 << t)) - 1
            vals = []
            for h in range(1 << (1 << t)):
                hn = h ^ Mt if h & 1 else h
                D = essential(hn, t)
                vals.append(CN[len(D)].get(project(hn, D), 99))
            fh.write(struct.pack(f"<{len(vals)}h", *vals))


def job(k, lmin, lmax, P, restrict=False, famsel=None):
    fams = families(k)
    if famsel is not None:
        fams = {n: f for n, f in fams.items() if n in famsel}
    M = (1 << (1 << k)) - 1
    names = list(fams)
    cubes = []
    for nm in names:
        fam = fams[nm]
        cs = [cube_tt(k, G, b) for (G, b) in fam]
        ok = covering_ok(k, fam)
        rk = gf2_rank(cs + [M])
        cons = consistent_odd(cs + [M])
        check(ok and cons, f"family {nm}")
        print(f"k={k} family {nm}: {len(cs)} cubes + full cube, covering={ok}, rank={rk}, consistent={cons}", flush=True)
        cubes.append(cs)
    rfile = "-"
    if restrict:
        rfile = os.path.join(SCR, "ctab.bin")
        make_ctab(rfile, k - 1)
    t0 = time.time()
    outs = run_kernel(k, lmin, lmax, P, rfile=rfile, fams=cubes)
    per_l, extra = parse_stats(outs)
    for l in sorted(per_l):
        s = per_l[l]
        e = l - k + 1
        check(s["viol16"] == 0, f"(16) k={k} l={l}")
        check(s["viol15"] == 0, f"(15) k={k} l={l}")
        check(s["violB"] == 0, f"(16B) k={k} l={l}")
        for q, nm in enumerate(names):
            check(2 * l >= 3 * k - 2 or s[f"sat{q}"] == 0, f"(19) k={k} l={l} {nm}")
        line = (f"k={k} l={l} e={e}: {s['cnt']} circuits; even {s['even']}; max W {s['maxW']} vs max(e+2,2e)="
                f"{max(e+2, 2*e)} viol {s['viol16']}; (15) selector cases {s['sel']}, max t {s['maxt']} (<=3e+1={3*e+1}),"
                f" max marked private {s['maxpriv']} (<=2e+1={2*e+1}) viol {s['viol15']}; case-B {s['caseB']} max W "
                f"{s['caseBmaxW']} (<=2e={2*e}) viol {s['violB']}; (19) satisfying: "
                + ", ".join(f"{nm}: {s[f'sat{q}']}" for q, nm in enumerate(names)))
        if restrict:
            check(s["rviol"] == 0, f"(12) k={k} l={l}")
            line += (f"; (12) new odd fns {s['rnew']}, (f,restriction) pairs {s['rpairs']}, worst slack {s['rworst']}"
                     f" (<=0), tight {s['rtight']}, viol {s['rviol']}")
        print(line, flush=True)
    for key in sorted(extra):
        print("   ", extra[key])
    print(f"[k={k} l={lmin}..{lmax} took {time.time()-t0:.0f}s with {P} workers]", flush=True)


if __name__ == "__main__":
    build()
    P = int(os.environ.get("SP246_P", "16"))
    for j in sys.argv[1:]:
        if j == "k3":
            job(3, 2, 4, 2, famsel=[])
        elif j == "k4":
            job(4, 3, 6, P, restrict=True)
        elif j == "k5":
            job(5, 4, 6, P, restrict=True)
        elif j == "k5x":
            job(5, 7, 7, P)
        elif j == "k6":
            job(6, 5, 7, P)
        elif j == "k6a":
            job(6, 5, 6, P)
        elif j == "k5all":
            job(5, 4, 7, P, famsel=["all half-cubes, both b"])
        elif j == "k6all":
            job(6, 5, 7, P, famsel=["all half-cubes, both b"])
        elif j == "k6b":
            job(6, 8, 8, P)
    print(f"failures: {len(FAIL)}")
    print("ALL PASS" if not FAIL else "SOME CHECKS FAILED")
    sys.exit(1 if FAIL else 0)
