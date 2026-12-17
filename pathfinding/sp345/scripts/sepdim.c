// Degree-B polynomial-calculus closure over F2 and separated-space dimension.
//
// C_B(F): polynomials with a PC derivation (axioms, linear combinations, x_j*g)
// whose lines all have degree <= B (Braun, arXiv 2609.23015, Sec. 3).
// With the Boolean axioms in F and k <= B, p in C_B iff ML(p) in C_B
// (Braun Lemma 3.2), so we work with multilinear polynomials and the rule
//   q in C_B, deg q <= B-1  ==>  ML(x_j q) in C_B.
// The largest U <= P_{<=k} with U cap C_B = 0 has dimension
//   sep(k) = #{multilinear monomials of degree <= k} - dim(C_B cap ML_{<=k}).
//
// Input (text): v B timelimit_s
//               nax, then per axiom: nterms mask...   (multilinear masks)
//               ntest, then per test: name nvec, per vector: nterms mask...
// Columns: monomials of degree <= B, graded colex order, so the highest set
// bit of a row is its top-degree leading monomial.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
#ifdef WIDE
typedef unsigned __int128 mask_t;
#define MAXV 127
static int popc(mask_t m) { return __builtin_popcountll((u64)m) + __builtin_popcountll((u64)(m >> 64)); }
static int ctzm(mask_t m) { return (u64)m ? __builtin_ctzll((u64)m) : 64 + __builtin_ctzll((u64)(m >> 64)); }
#else
typedef uint64_t mask_t;
#define MAXV 63
static int popc(mask_t m) { return __builtin_popcountll(m); }
static int ctzm(mask_t m) { return __builtin_ctzll(m); }
#endif
static int read_mask(FILE *f, mask_t *out) {
	char buf[64];
	if (fscanf(f, "%63s", buf) != 1)
		return 0;
	mask_t m = 0;
	for (char *p = buf; *p; p++)
		m = m * 10 + (mask_t)(*p - '0');
	*out = m;
	return 1;
}
static int V, B;
static unsigned long binom[130][130];
static long off[131];
static long N;
static int W;
static mask_t *colmask;
static u64 **piv;
static long npiv;
static long *stack[131];
static long stn[131], stcap[131];

static long rank_mask(mask_t m) {
	int d = popc(m);
	long r = 0;
	int i = 0;
	while (m) {
		int p = ctzm(m);
		r += binom[p][i + 1];
		i++;
		m &= m - 1;
	}
	return off[d] + r;
}

static long reduce(u64 *r) {
	int w = W - 1;
	for (;;) {
		while (w >= 0 && r[w] == 0)
			w--;
		if (w < 0)
			return -1;
		int b = 63 - __builtin_clzll(r[w]);
		long c = (long)w * 64 + b;
		u64 *p = piv[c];
		if (!p)
			return c;
		for (int i = 0; i <= w; i++)
			r[i] ^= p[i];
	}
}

static void push(int d, long c) {
	if (stn[d] == stcap[d]) {
		stcap[d] = stcap[d] ? 2 * stcap[d] : 1024;
		stack[d] = realloc(stack[d], stcap[d] * sizeof(long));
	}
	stack[d][stn[d]++] = c;
}

static int insert(u64 *r) {
	long c = reduce(r);
	if (c < 0)
		return 0;
	int nw = (int)(c / 64) + 1;
	u64 *p = malloc(nw * sizeof(u64));
	if (!p) {
		fprintf(stderr, "out of memory\n");
		exit(2);
	}
	memcpy(p, r, nw * sizeof(u64));
	piv[c] = p;
	npiv++;
	int d = popc(colmask[c]);
	if (d <= B - 1)
		push(d, c);
	return 1;
}

static int read_poly(FILE *f, u64 *r) {
	long nt;
	if (fscanf(f, "%ld", &nt) != 1)
		return -1;
	memset(r, 0, W * sizeof(u64));
	int maxd = 0;
	for (long t = 0; t < nt; t++) {
		mask_t m;
		if (!read_mask(f, &m))
			return -1;
		int d = popc(m);
		if (d > maxd)
			maxd = d;
		if (d > B) {
			// caller discards polynomials of degree > B
			continue;
		}
		long idx = rank_mask(m);
		r[idx / 64] ^= 1ULL << (idx % 64);
	}
	return maxd;
}

int main(int argc, char **argv) {
	FILE *f = argc > 1 ? fopen(argv[1], "r") : stdin;
	double tlim;
	if (!f || fscanf(f, "%d %d %lf", &V, &B, &tlim) != 3) {
		fprintf(stderr, "bad input\n");
		return 1;
	}
	if (V > MAXV || B > V) {
		fprintf(stderr, "need V<=%d, B<=V\n", MAXV);
		return 1;
	}
	for (int i = 0; i <= 129; i++) {
		binom[i][0] = 1;
		for (int j = 1; j <= i; j++)
			binom[i][j] = binom[i - 1][j - 1] + (j <= i - 1 ? binom[i - 1][j] : 0);
	}
	off[0] = 0;
	for (int d = 0; d <= B; d++)
		off[d + 1] = off[d] + binom[V][d];
	N = off[B + 1];
	W = (int)((N + 63) / 64);
	colmask = malloc(N * sizeof(mask_t));
	for (int d = 0; d <= B; d++) {
		long i = off[d];
		if (d == 0) {
			colmask[i] = 0;
			continue;
		}
		mask_t m = ((mask_t)1 << d) - 1;
		mask_t lim = (mask_t)1 << V;
		while (m < lim) {
			colmask[i++] = m;
			mask_t c = m & -m, r = m + c;
			m = (((r ^ m) >> 2) / c) | r;
		}
		if (i != off[d + 1]) {
			fprintf(stderr, "enum error\n");
			return 1;
		}
	}
	for (long i = 0; i < N; i++)
		if (rank_mask(colmask[i]) != i) {
			fprintf(stderr, "rank error\n");
			return 1;
		}
	piv = calloc(N, sizeof(u64 *));
	u64 *r = malloc(W * sizeof(u64));
	clock_t t0 = clock();

	int nax;
	if (fscanf(f, "%d", &nax) != 1)
		return 1;
	long used = 0;
	int refuted = 0, complete = 1;
	for (int a = 0; a < nax; a++) {
		int d = read_poly(f, r);
		if (d < 0)
			return 1;
		if (d > B)
			continue;
		used++;
		insert(r);
	}
	long nprod = 0;
	for (;;) {
		if (piv[0]) {
			refuted = 1;
			break;
		}
		int d = 0;
		while (d < B && stn[d] == 0)
			d++;
		if (d >= B)
			break;
		long c = stack[d][--stn[d]];
		u64 *p = piv[c];
		int nw = (int)(c / 64) + 1;
		for (int j = 0; j < V; j++) {
			memset(r, 0, W * sizeof(u64));
			for (int w = 0; w < nw; w++) {
				u64 x = p[w];
				while (x) {
					int b = __builtin_ctzll(x);
					x &= x - 1;
					long idx = rank_mask(colmask[(long)w * 64 + b] | ((mask_t)1 << j));
					r[idx / 64] ^= 1ULL << (idx % 64);
				}
			}
			insert(r);
			nprod++;
			if (piv[0])
				break;
		}
		if ((nprod & 1023) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlim) {
			complete = 0;
			break;
		}
	}
	double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
	printf("V %d B %d N %ld axioms_used %ld products %ld pivots %ld refuted %d complete %d time %.2f\n",
	       V, B, N, used, nprod, npiv, refuted, complete, el);
	for (int k = 0; k <= B; k++) {
		long cnt = 0;
		if (refuted)
			cnt = off[k + 1];
		else
			for (long c = 0; c < off[k + 1]; c++)
				if (piv[c])
					cnt++;
		printf("k %d nML %ld dimC %ld sep %ld\n", k, off[k + 1], cnt, off[k + 1] - cnt);
	}
	int ntest;
	if (fscanf(f, "%d", &ntest) != 1)
		ntest = 0;
	for (int t = 0; t < ntest; t++) {
		char name[128];
		long nv;
		if (fscanf(f, "%127s %ld", name, &nv) != 2)
			return 1;
		u64 **tp = calloc(N, sizeof(u64 *));
		long zero = 0, kmax = 0;
		for (long i = 0; i < nv; i++) {
			int d = read_poly(f, r);
			if (d < 0 || d > B) {
				fprintf(stderr, "bad test vector\n");
				return 1;
			}
			if (d > kmax)
				kmax = d;
			if (refuted) {
				zero++;
				continue;
			}
			// reduce against closure pivots and earlier test vectors
			int w = W - 1;
			long c;
			for (;;) {
				while (w >= 0 && r[w] == 0)
					w--;
				if (w < 0) {
					c = -1;
					break;
				}
				int b = 63 - __builtin_clzll(r[w]);
				c = (long)w * 64 + b;
				u64 *p = piv[c] ? piv[c] : tp[c];
				if (!p)
					break;
				for (int i2 = 0; i2 <= w; i2++)
					r[i2] ^= p[i2];
			}
			if (c < 0) {
				zero++;
				continue;
			}
			int nw = (int)(c / 64) + 1;
			tp[c] = malloc(nw * sizeof(u64));
			memcpy(tp[c], r, nw * sizeof(u64));
		}
		// zero counts dim(U cap C_B) only if the test vectors are independent;
		// callers pass monomial bases, which are.
		printf("test %s dimU %ld maxdeg %ld dim_U_cap_C %ld separated %d\n", name, nv, kmax, zero,
		       zero == 0);
		for (long c = 0; c < N; c++)
			free(tp[c]);
		free(tp);
	}
	return 0;
}
