/* SPDX-License-Identifier: Apache-2.0 */
/*
 * (1+4) cartesian genetic programming over up to 1024 rows and 64 inputs, with AND, OR and NOT
 * gates, seeded with a known circuit or from random genes.
 *
 * Usage: bigcgp FILE GENES LIMIT SECONDS THREADS OUT [PENALTY [PATIENCE [SEED [BUMP]]]]
 *   FILE: a one-hot table, "L R" and L row masks in hex (bit v = column v; wires 0..L-1 are the
 *   rows, L..L+R-1 the columns), or any rows, "rows NI NR" and NR lines "INPUTS TARGET" (INPUTS in
 *   hex, bit i = input i); then "G" and G lines "op a b" (op 0 AND, 1 OR, 2 NOT; gates follow the
 *   inputs, the last gate is the output). G may be 0: random genes.
 *   GENES: genome length. Longer than the seed: random unread gates are mixed in, and the search
 *   drifts towards fewer gates in use. Shorter: random seed gates are cut out (their readers take
 *   an operand) and the search repairs the wrong rows.
 *   Score = weight of the wrong rows + PENALTY * max(0, gates in use - LIMIT); a child is kept
 *   when it scores no worse. Every row weighs 1 unless BUMP > 0: then a thread that has not
 *   improved for BUMP children adds 1 to the weight of each row it has wrong (breakout). A thread
 *   that has not improved for PATIENCE children restarts from the seed with weights reset.
 * Stops when a thread has no wrong row and at most LIMIT gates in use; OUT gets that circuit,
 * compacted, in the FILE gate format.
 */
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define WORDS 16
#define MAXG 512
#define MAXI 64
#define LAMBDA 4

typedef uint64_t row_t[WORDS];

static int L, R, NI, GEN, LIMIT, PENALTY = 4, SEEDLEN, NROWS;
static unsigned long long rowin[WORDS * 64];
static long PATIENCE = 2000000, BUMP;
static row_t inval[MAXI], target, care;
static int seed_op[MAXG], seed_a[MAXG], seed_b[MAXG];
static volatile int done;

struct genome {
	int op[MAXG], a[MAXG], b[MAXG];
};

static inline uint64_t rnd(uint64_t *s)
{
	*s ^= *s << 13;
	*s ^= *s >> 7;
	*s ^= *s << 17;
	return *s;
}

static int active(const struct genome *g, unsigned char *act)
{
	memset(act, 0, NI + GEN);
	act[NI + GEN - 1] = 1;
	int n = 0;
	for (int j = GEN - 1; j >= 0; j--) {
		if (!act[NI + j])
			continue;
		n++;
		act[g->a[j]] = 1;
		if (g->op[j] != 2)
			act[g->b[j]] = 1;
	}
	return n;
}

/* Values of wires from gate `from` on into v (wires below come from base). */
static void eval_from(const struct genome *g, row_t *v, row_t *base, int from)
{
	for (int j = from; j < GEN; j++) {
		int x = NI + j, a = g->a[j], b = g->b[j];
		const uint64_t *va = a >= NI + from ? v[a] : base[a];
		const uint64_t *vb = b >= NI + from ? v[b] : base[b];
		uint64_t *o = v[x];
		switch (g->op[j]) {
		case 0:
			for (int k = 0; k < WORDS; k++)
				o[k] = va[k] & vb[k];
			break;
		case 1:
			for (int k = 0; k < WORDS; k++)
				o[k] = va[k] | vb[k];
			break;
		default:
			for (int k = 0; k < WORDS; k++)
				o[k] = ~va[k];
		}
	}
}

static int wrong(row_t *v)
{
	int e = 0;
	const uint64_t *o = v[NI + GEN - 1];
	for (int k = 0; k < WORDS; k++)
		e += __builtin_popcountll((o[k] ^ target[k]) & care[k]);
	return e;
}

/* Weight of the wrong rows. */
static int weighed(row_t *v, const int *wt)
{
	int e = 0;
	const uint64_t *o = v[NI + GEN - 1];
	for (int k = 0; k < WORDS; k++)
		for (uint64_t m = (o[k] ^ target[k]) & care[k]; m; m &= m - 1)
			e += wt[k * 64 + __builtin_ctzll(m)];
	return e;
}

static void bump(row_t *v, int *wt)
{
	const uint64_t *o = v[NI + GEN - 1];
	for (int k = 0; k < WORDS; k++)
		for (uint64_t m = (o[k] ^ target[k]) & care[k]; m; m &= m - 1)
			wt[k * 64 + __builtin_ctzll(m)]++;
}

static int score(int err, int act)
{
	return err + PENALTY * (act > LIMIT ? act - LIMIT : 0);
}

/* The seed fitted to GEN genes. */
static void from_seed(struct genome *g, uint64_t *rs)
{
	int op[MAXG], a[MAXG], b[MAXG], n = SEEDLEN;
	if (!n) {
		for (int j = 0; j < GEN; j++) {
			g->op[j] = rnd(rs) % 3;
			g->a[j] = rnd(rs) % (NI + j);
			g->b[j] = rnd(rs) % (NI + j);
		}
		return;
	}
	memcpy(op, seed_op, sizeof(op));
	memcpy(a, seed_a, sizeof(a));
	memcpy(b, seed_b, sizeof(b));
	while (n > GEN) {               /* cut a gate: readers take one of its operands */
		int j = rnd(rs) % (n - 1), w = NI + j;
		int take = op[j] == 2 || rnd(rs) & 1 ? a[j] : b[j];
		for (int k = j + 1; k < n; k++) {
			if (a[k] == w) a[k] = take;
			if (b[k] == w) b[k] = take;
			if (a[k] > w) a[k]--;
			if (b[k] > w) b[k]--;
		}
		memmove(op + j, op + j + 1, (n - j - 1) * sizeof(int));
		memmove(a + j, a + j + 1, (n - j - 1) * sizeof(int));
		memmove(b + j, b + j + 1, (n - j - 1) * sizeof(int));
		n--;
	}
	while (n < GEN) {               /* insert an unread random gate */
		int j = rnd(rs) % n, w = NI + j;  /* before the output */
		for (int k = j; k < n; k++) {
			if (a[k] >= w) a[k]++;
			if (b[k] >= w) b[k]++;
		}
		memmove(op + j + 1, op + j, (n - j) * sizeof(int));
		memmove(a + j + 1, a + j, (n - j) * sizeof(int));
		memmove(b + j + 1, b + j, (n - j) * sizeof(int));
		op[j] = rnd(rs) % 3;
		a[j] = rnd(rs) % w;
		b[j] = rnd(rs) % w;
		n++;
	}
	memcpy(g->op, op, sizeof(op));
	memcpy(g->a, a, sizeof(a));
	memcpy(g->b, b, sizeof(b));
}

static void write_out(const char *path, const struct genome *g)
{
	unsigned char act[MAXI + MAXG];
	int ren[MAXI + MAXG], n = 0;
	active(g, act);
	for (int i = 0; i < NI; i++)
		ren[i] = i;
	for (int j = 0; j < GEN; j++)
		if (act[NI + j])
			ren[NI + j] = NI + n++;
	FILE *f = fopen(path, "w");
	if (NROWS) {
		fprintf(f, "rows %d %d\n", NI, NROWS);
		for (int r = 0; r < NROWS; r++)
			fprintf(f, "%llx %d\n", rowin[r], (int)(target[r / 64] >> (r % 64) & 1));
	} else
		fprintf(f, "%d %d\n", L, R);
	for (int u = 0; u < L && !NROWS; u++) {
		uint64_t m = 0;
		for (int v = 0; v < R; v++) {
			int r = u * R + v;
			m |= (target[r / 64] >> (r % 64) & 1) << v;
		}
		fprintf(f, "%llx\n", (unsigned long long)m);
	}
	fprintf(f, "%d\n", n);
	for (int j = 0; j < GEN; j++)
		if (act[NI + j])
			fprintf(f, "%d %d %d\n", g->op[j], ren[g->a[j]], g->op[j] == 2 ? ren[g->a[j]] : ren[g->b[j]]);
	fclose(f);
}

int main(int argc, char **argv)
{
	if (argc < 7) {
		fprintf(stderr, "usage: bigcgp FILE GENES LIMIT SECONDS THREADS OUT [PENALTY [PATIENCE [SEED [BUMP]]]]\n");
		return 1;
	}
	FILE *f = fopen(argv[1], "r");
	char head[16];
	if (!f || fscanf(f, "%15s", head) != 1) {
		fprintf(stderr, "bad FILE\n");
		return 1;
	}
	if (!strcmp(head, "rows")) {
		if (fscanf(f, "%d %d", &NI, &NROWS) != 2 || NI > MAXI || NROWS > WORDS * 64) {
			fprintf(stderr, "bad FILE header\n");
			return 1;
		}
		for (int r = 0; r < NROWS; r++) {
			unsigned long long x;
			int t;
			if (fscanf(f, "%llx %d", &x, &t) != 2)
				return 1;
			care[r / 64] |= 1ull << (r % 64);
			if (t)
				target[r / 64] |= 1ull << (r % 64);
			for (int i = 0; i < NI; i++)
				if (x >> i & 1)
					inval[i][r / 64] |= 1ull << (r % 64);
			rowin[r] = x;
		}
	} else {
		L = atoi(head);
		if (fscanf(f, "%d", &R) != 1 || L * R > WORDS * 64 || L + R > MAXI) {
			fprintf(stderr, "bad FILE\n");
			return 1;
		}
		NI = L + R;
	}
	for (int u = 0; u < L && !NROWS; u++) {
		unsigned long long m;
		if (fscanf(f, "%llx", &m) != 1)
			return 1;
		for (int v = 0; v < R; v++) {
			int r = u * R + v;
			care[r / 64] |= 1ull << (r % 64);
			if (m >> v & 1)
				target[r / 64] |= 1ull << (r % 64);
			inval[u][r / 64] |= 1ull << (r % 64);
			inval[L + v][r / 64] |= 1ull << (r % 64);
		}
	}
	if (fscanf(f, "%d", &SEEDLEN) != 1 || SEEDLEN < 0 || SEEDLEN > MAXG)
		return 1;
	for (int j = 0; j < SEEDLEN; j++)
		if (fscanf(f, "%d %d %d", &seed_op[j], &seed_a[j], &seed_b[j]) != 3 ||
		    seed_a[j] >= NI + j || seed_b[j] >= NI + j)
			return 1;
	fclose(f);
	GEN = atoi(argv[2]);
	LIMIT = atoi(argv[3]);
	double seconds = atof(argv[4]);
	int threads = atoi(argv[5]);
	const char *out = argv[6];
	if (argc > 7) PENALTY = atoi(argv[7]);
	if (argc > 8) PATIENCE = atol(argv[8]);
	uint64_t seed0 = argc > 9 ? strtoull(argv[9], NULL, 10) : (uint64_t)time(NULL);
	if (argc > 10) BUMP = atol(argv[10]);
	if (GEN < 2 || GEN > MAXG) {
		fprintf(stderr, "GENES must be 2..%d\n", MAXG);
		return 1;
	}
	double t0 = omp_get_wtime();
	long total = 0;
	int best_global = 1 << 30;

	#pragma omp parallel num_threads(threads) reduction(+:total)
	{
		uint64_t rs = seed0 * 0x9e3779b97f4a7c15ull + omp_get_thread_num() * 0x632be59bd9b4e019ull + 1;
		struct genome *par = malloc(sizeof(*par)), *kid = malloc(LAMBDA * sizeof(*kid));
		row_t *pv = aligned_alloc(64, (MAXI + MAXG) * sizeof(row_t));
		row_t *kv = aligned_alloc(64, LAMBDA * (MAXI + MAXG) * sizeof(row_t));
		unsigned char act[MAXI + MAXG];
		int pscore = 0, pact = 0, perr = 0, wt[WORDS * 64];
		long since = PATIENCE, stuck = 0, n = 0;
		while (!done) {
			if (since >= PATIENCE) {
				from_seed(par, &rs);
				memcpy(pv, inval, sizeof(row_t) * NI);
				eval_from(par, pv, pv, 0);
				for (int r = 0; r < WORDS * 64; r++)
					wt[r] = 1;
				perr = wrong(pv);
				pact = active(par, act);
				pscore = score(weighed(pv, wt), pact);
				since = stuck = 0;
			}
			if (BUMP && stuck >= BUMP) {
				bump(pv, wt);
				pscore = score(weighed(pv, wt), pact);
				stuck = 0;
			}
			int bi = -1, bs = 1 << 30, berr = 0, bact = 0, bfrom = 0;
			int from[LAMBDA];
			for (int c = 0; c < LAMBDA; c++) {
				struct genome *k = &kid[c];
				*k = *par;
				active(par, act);
				int lo = GEN;
				for (;;) {
					int j = rnd(&rs) % GEN, what = rnd(&rs) % 3, w = NI + j;
					if (what == 0)
						k->op[j] = rnd(&rs) % 3;
					else if (what == 1)
						k->a[j] = rnd(&rs) % w;
					else
						k->b[j] = rnd(&rs) % w;
					if (j < lo)
						lo = j;
					if (act[w] && (what != 2 || k->op[j] != 2))
						break;
				}
				row_t *v = kv + c * (MAXI + MAXG);
				eval_from(k, v, pv, lo);
				/* the output always lies at or above lo, so it is in v */
				int e = wrong(v), a = active(k, act);
				int s = score(BUMP ? weighed(v, wt) : e, a);
				from[c] = lo;
				if (s <= bs) {
					bs = s, bi = c, berr = e, bact = a, bfrom = lo;
				}
			}
			n += LAMBDA;
			since += LAMBDA;
			stuck += LAMBDA;
			if (bs <= pscore) {
				if (bs < pscore)
					since = stuck = 0;
				*par = kid[bi];
				row_t *v = kv + bi * (MAXI + MAXG);
				memcpy(pv + NI + bfrom, v + NI + bfrom, (GEN - bfrom) * sizeof(row_t));
				pscore = bs, perr = berr, pact = bact;
				if (perr == 0 && pact <= LIMIT) {
					#pragma omp critical
					if (!done) {
						done = 1;
						write_out(out, par);
						printf("FOUND %d gates in use, %.0fs\n", pact, omp_get_wtime() - t0);
						fflush(stdout);
					}
				}
			}
			(void)from;
			if ((n & 0xfffff) == 0) {
				#pragma omp critical
				if (pscore < best_global) {
					best_global = pscore;
					printf("t=%.0fs thread %d: score %d (wrong %d, in use %d)\n",
					       omp_get_wtime() - t0, omp_get_thread_num(), pscore, perr, pact);
					fflush(stdout);
				}
				if (omp_get_wtime() - t0 > seconds)
					done = 1;
			}
		}
		total += n;
		free(par);
		free(kid);
		free(pv);
		free(kv);
	}
	double secs = omp_get_wtime() - t0;
	printf("%.3g children in %.0fs (%.3g/s), best score %d\n", (double)total, secs, total / secs, best_global);
	return 0;
}
