#!/usr/bin/env python3
"""Side project 248, item (11), m = 6, 7, 8: direct enumeration of ALL 2^21, 2^28, 2^36 upper-triangular
binary matrices (embedded C, OpenMP), each reduced by the post's column-by-column procedure to a partial
permutation; the class counts are compared with the column-by-column (Markov) distribution, which
b_flags.py uses for the histograms.  Self-contained (writes and compiles its own C source)."""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(HERE, "build")
os.makedirs(BUILD, exist_ok=True)

CSRC = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static int M;
static uint64_t RAD[9];      /* RAD[j] = prod_{t<j} (t+2): mixed radix of the class code */
static uint64_t NCODE;

static inline int hb(uint32_t w) { return 31 - __builtin_clz(w); }

/* U[k]: row k of the accumulated row-operation matrix (bitmask over original rows).
   The current column j of the working matrix is U * col_j restricted to rows <= j; column
   operations only zero the entries in occupied pivot rows (earlier pivot columns are unit vectors). */
static void dfs(int j, const uint32_t *U, uint32_t occ, uint64_t code, uint64_t *cnt) {
    uint32_t lim = 1u << (j + 1);
    if (j == M - 1) {                       /* last column: Gray-code enumeration, no state update */
        uint32_t Ucol[8];
        for (int b = 0; b < M; b++) {
            uint32_t c = 0;
            for (int k = 0; k < M; k++) c |= ((U[k] >> b) & 1u) << k;
            Ucol[b] = c;
        }
        uint32_t v = 0, nocc = ~occ;
        cnt[code]++;                         /* column zero: no pivot */
        for (uint32_t i = 1; i < lim; i++) {
            v ^= Ucol[__builtin_ctz(i)];
            uint32_t w = v & nocc & (lim - 1);
            cnt[code + (w ? (uint64_t)(hb(w) + 1) * RAD[j] : 0)]++;
        }
        return;
    }
    for (uint32_t col = 0; col < lim; col++) {
        uint32_t v = 0;
        for (int k = 0; k <= j; k++) v |= (uint32_t)__builtin_parity(U[k] & col) << k;
        uint32_t w = v & ~occ & (lim - 1);
        if (!w) { dfs(j + 1, U, occ, code, cnt); continue; }
        int p = hb(w);
        uint32_t V[8];
        memcpy(V, U, sizeof(V));
        uint32_t above = w & ((1u << p) - 1);
        while (above) { int k = __builtin_ctz(above); above &= above - 1; V[k] ^= V[p]; }
        dfs(j + 1, V, occ | (1u << p), code + (uint64_t)(p + 1) * RAD[j], cnt);
    }
}

int main(int argc, char **argv) {
    M = atoi(argv[1]);
    int K = atoi(argv[2]);                  /* columns 0..K-1 enumerated as parallel tasks */
    RAD[0] = 1;
    for (int j = 0; j < M; j++) RAD[j + 1] = RAD[j] * (uint64_t)(j + 2);
    NCODE = RAD[M];
    int nb = K * (K + 1) / 2;
    uint64_t ntask = 1ull << nb;
    uint64_t *tot = calloc(NCODE, sizeof(uint64_t));
    #pragma omp parallel
    {
        uint64_t *cnt = calloc(NCODE, sizeof(uint64_t));
        #pragma omp for schedule(dynamic, 1)
        for (uint64_t t = 0; t < ntask; t++) {
            uint32_t U[8];
            for (int k = 0; k < 8; k++) U[k] = 1u << k;
            uint32_t occ = 0; uint64_t code = 0; int off = 0;
            for (int j = 0; j < K; j++) {
                uint32_t col = (uint32_t)((t >> off) & ((1u << (j + 1)) - 1)); off += j + 1;
                uint32_t v = 0;
                for (int k = 0; k <= j; k++) v |= (uint32_t)__builtin_parity(U[k] & col) << k;
                uint32_t w = v & ~occ & ((1u << (j + 1)) - 1);
                if (w) {
                    int p = hb(w);
                    uint32_t above = w & ((1u << p) - 1);
                    while (above) { int k = __builtin_ctz(above); above &= above - 1; U[k] ^= U[p]; }
                    occ |= 1u << p; code += (uint64_t)(p + 1) * RAD[j];
                }
            }
            dfs(K, U, occ, code, cnt);
        }
        #pragma omp critical
        for (uint64_t c = 0; c < NCODE; c++) tot[c] += cnt[c];
        free(cnt);
    }
    for (uint64_t c = 0; c < NCODE; c++) if (tot[c]) printf("%llu %llu\n", (unsigned long long)c, (unsigned long long)tot[c]);
    return 0;
}
"""


def markov(m):
    out = {}

    def rec(j, piv, occ, cnt):
        if j == m:
            out[tuple(piv)] = cnt
            return
        un = [i for i in range(j + 1) if i not in occ]
        no, u = len(occ), len(un)
        for k, r in enumerate(reversed(un), start=1):
            rec(j + 1, piv + [r], occ | {r}, cnt * 2 ** no * 2 ** (u - k))
        rec(j + 1, piv + [-1], occ, cnt * 2 ** no)

    rec(0, [], frozenset(), 1)
    return out


def decode(code, m):
    piv = []
    for j in range(m):
        d = code % (j + 2)
        code //= j + 2
        piv.append(d - 1)
    return tuple(piv)


src = os.path.join(BUILD, "brute.c")
exe = os.path.join(BUILD, "brute")
with open(src, "w") as f:
    f.write(CSRC)
subprocess.run(["gcc", "-O3", "-march=native", "-fopenmp", "-o", exe, src], check=True)
env = dict(os.environ, OMP_NUM_THREADS="16")
FAIL = []
for m, K in [(4, 2), (5, 3), (6, 3), (7, 4), (8, 4)]:
    t0 = time.time()
    out = subprocess.run([exe, str(m), str(K)], check=True, capture_output=True, text=True, env=env).stdout
    bf = {}
    for line in out.strip().split("\n"):
        c, n = map(int, line.split())
        bf[decode(c, m)] = n
    mk = markov(m)
    tot = sum(bf.values())
    ok = bf == mk and tot == 2 ** (m * (m + 1) // 2)
    rk = [0] * (m + 1)
    for pv, n in bf.items():
        rk[sum(1 for p in pv if p >= 0)] += n
    print(("PASS" if ok else "FAIL") + f" m={m}: enumerated {tot} = 2^{m*(m+1)//2} matrices, {len(bf)} classes, "
          f"counts equal the Markov distribution; rank counts {rk}  ({time.time()-t0:.1f} s)", flush=True)
    if not ok:
        FAIL.append(m)
print("ALL PASS" if not FAIL else f"FAILURES {FAIL}")
