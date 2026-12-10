/* SPDX-License-Identifier: Apache-2.0 */
/*
 * Stochastic search (Cartesian genetic programming, 1+lambda, no crossover) for a
 * fan-in-two AND/OR circuit, optionally with NOT, with at most K gates.
 *
 * Usage: cgp TARGET K SECONDS THREADS OUT.json MODE [SEED.json...]
 *   TARGET  a-b,c-d,...  edge function of a graph: OR over edges of x_a AND x_b
 *           thr:N:T      true when at least T of the N inputs are true
 *           tt:N:HEX     truth table of N inputs, row x is bit x of the hex number
 *           N and the vertex count are at most 9
 *   MODE    full         score is the number of wrong rows
 *           weighted     weighted wrong rows; weights grow on rows that stay wrong
 *           crit         weighted, over minimal true and maximal false rows only
 *                        (enough for a monotone circuit, so monotone targets only)
 *           append +not to full or weighted to allow NOT gates, or +notgate to
 *           also require a NOT that reads a gate, and no NOT that reads a NOT
 * With seed circuits (K gates or more), each start drops random gates from one of
 * them; otherwise starts are random. +notgate also takes shorter seeds and pads
 * them with unused gates. A miss proves nothing.
 * CGP_SEED=<number> in the environment makes a single-thread run repeatable.
 *
 * Build: gcc -O3 -march=native -fopenmp -o cgp cgp.c
 * Add -DCGP_RNG_AES and -lgcrypt for libgcrypt AES-CTR random numbers.
 *
 * That generic build takes any task. For speed, build.sh fixes the task shape at
 * compile time (CGP_NV, CGP_K, CGP_W, CGP_NOT, CGP_NOTGATE, CGP_MODE); such a
 * binary refuses other shapes. "cgp --flags TARGET K MODE" prints the flags.
 */
#ifdef CGP_RNG_AES
#include <gcrypt.h>
#endif
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXV 9
#define MAXW 8              /* 64-bit words for 2^MAXV rows */
#define MAXROWS (64 * MAXW)
#define MAXK 64
#define MAXE 36
#define MAXSEED 256
#define LAMBDA 4
#define STALL 2000          /* generations without gain before reweighting */
#define RESTART_FULL 400000 /* generations without gain before a restart */
#define RESTART_WEIGHTED 2000000
#ifndef NOT_PENALTY
#define NOT_PENALTY 4       /* score, in rows, while the +notgate demand is unmet */
#endif

enum { OP_AND, OP_OR, OP_NOT };
enum { MODE_FULL, MODE_WEIGHTED, MODE_CRIT };
static const char *const opname[] = { "and", "or", "not" };

struct gene { uint8_t op, a, b; };      /* NOT reads a only */
struct circ { int k; struct gene g[MAXK]; };

/* Rows a candidate is scored on, bit-sliced into W words. */
struct table {
	int W, nrows;
	uint64_t in[MAXV][MAXW], tgt[MAXW], valid[MAXW];
};

static int nv, K, allow_not, need_not;

/* The task shape: constants in a specialised build, variables otherwise. */
#ifdef CGP_K
#if !defined(CGP_NV) || !defined(CGP_W) || !defined(CGP_NOT) || !defined(CGP_NOTGATE) || \
    !defined(CGP_MODE)
#error "define all of CGP_NV CGP_K CGP_W CGP_NOT CGP_NOTGATE CGP_MODE, or none (see build.sh)"
#endif
#define NV CGP_NV
#define NK CGP_K
#define ALLOW_NOT CGP_NOT
#define NEED_NOT CGP_NOTGATE
#else
#define NV nv
#define NK K
#define ALLOW_NOT allow_not
#define NEED_NOT need_not
#endif
static uint8_t truth[MAXROWS];
static struct table all, crit;
static struct circ seeds[MAXSEED];
static int nseeds;

#ifdef CGP_RNG_AES
/* Per-thread AES-128-CTR keystream, refilled in large batches for the bulk cipher code. */
#define RNG_WORDS 2048

struct rng {
	gcry_cipher_hd_t h;
	unsigned pos;
	uint64_t buf[RNG_WORDS] __attribute__((aligned(64)));
};

static void rng_refill(struct rng *r)
{
	/* in place: earlier output XOR fresh keystream is as good as keystream */
	if (gcry_cipher_encrypt(r->h, r->buf, sizeof(r->buf), NULL, 0))
		abort();
	r->pos = 0;
}

static void rng_init(struct rng *r, uint64_t seed)
{
	uint64_t key[2] = { seed, ~seed }, ctr[2] = { 0, 0 };

	if (gcry_cipher_open(&r->h, GCRY_CIPHER_AES128, GCRY_CIPHER_MODE_CTR, 0) ||
	    gcry_cipher_setkey(r->h, key, sizeof(key)) ||
	    gcry_cipher_setctr(r->h, ctr, sizeof(ctr)))
		abort();
	memset(r->buf, 0, sizeof(r->buf));
	rng_refill(r);
}

static void rng_close(struct rng *r)
{
	gcry_cipher_close(r->h);
}

static inline uint64_t rnd(struct rng *r)
{
	if (__builtin_expect(r->pos == RNG_WORDS, 0))
		rng_refill(r);
	return r->buf[r->pos++];
}
#else
/* xorshift64 */
struct rng {
	uint64_t s;
};

static void rng_init(struct rng *r, uint64_t seed)
{
	r->s = seed;
}

static void rng_close(struct rng *r)
{
	(void)r;
}

static inline uint64_t rnd(struct rng *r)
{
	r->s ^= r->s << 13;
	r->s ^= r->s >> 7;
	r->s ^= r->s << 17;
	return r->s;
}
#endif

static inline unsigned rndn(struct rng *s, unsigned n)
{
	return (unsigned)(((rnd(s) >> 32) * n) >> 32);
}

/*
 * Computes the wires of gates from..k-1 into v, whose earlier wires must already hold
 * this circuit's values. Fills diff with the wrong rows and returns their number.
 */
static __attribute__((always_inline)) inline int
eval_from(const struct circ *c, const struct table *t, const int W, const int k,
	  const int from, uint64_t (*v)[MAXW], uint64_t *diff)
{
	int n = 0;

	/* with a constant gate count this unrolls into one straight run of gates */
#pragma GCC unroll 64
	for (int i = 0; i < k; i++) {
		if (i < from)
			continue;

		struct gene g = c->g[i];
		uint64_t isor = -(uint64_t)(g.op == OP_OR);
		uint64_t isnot = -(uint64_t)(g.op == OP_NOT);

		for (int w = 0; w < W; w++) {
			uint64_t a = v[g.a][w], b = v[g.b][w];
			uint64_t two = (a & b) | ((a ^ b) & isor);

			v[NV + i][w] = ALLOW_NOT ? (two & ~isnot) | (~a & isnot) : two;
		}
	}
	for (int w = 0; w < W; w++) {
		diff[w] = (v[NV + k - 1][w] ^ t->tgt[w]) & t->valid[w];
		n += __builtin_popcountll(diff[w]);
	}
	return n;
}

static __attribute__((always_inline)) inline void
load_inputs(const struct table *t, const int W, uint64_t (*v)[MAXW])
{
	for (int i = 0; i < NV; i++)
		for (int w = 0; w < W; w++)
			v[i][w] = t->in[i][w];
}

static __attribute__((always_inline)) inline int
eval(const struct circ *c, const struct table *t, const int W, const int k, uint64_t *diff)
{
	uint64_t v[MAXV + MAXK][MAXW];

	load_inputs(t, W, v);
	return eval_from(c, t, W, k, 0, v, diff);
}

static __attribute__((always_inline)) inline long
weigh(const uint64_t *diff, const uint32_t *wt, const int W)
{
	long s = 0;

	for (int w = 0; w < W; w++)
		for (uint64_t d = diff[w]; d; d &= d - 1)
			s += wt[64 * w + __builtin_ctzll(d)];
	return s;
}

#ifdef CHECK_INCR
/* Compare a shortcut result with a full evaluation. */
static __attribute__((always_inline)) inline void
check_child(const struct circ *c, const struct table *t, const int W, const uint64_t *d, int n)
{
	uint64_t full[MAXW];

	if (eval(c, t, W, NK, full) != n || memcmp(full, d, sizeof(full[0]) * W)) {
		fprintf(stderr, "cgp: shortcut evaluation differs from full evaluation\n");
		abort();
	}
}
#endif

static uint8_t random_op(struct rng *s)
{
	if (ALLOW_NOT && !rndn(s, 8))
		return OP_NOT;
	return rnd(s) & 1;
}

static void random_operands(struct gene *g, int i, struct rng *s)
{
	g->a = rndn(s, NV + i);
	do
		g->b = rndn(s, NV + i);
	while (g->b == g->a);
}

/* Remove gate j; its readers take one of its operands or a random earlier wire. */
static void drop_gate(struct circ *c, int j, struct rng *s)
{
	struct gene old = c->g[j];

	for (int i = j; i < c->k - 1; i++) {
		struct gene g = c->g[i + 1];
		uint8_t *in[2] = { &g.a, &g.b };

		for (int t = 0; t < 2; t++) {
			if (*in[t] == NV + j) {
				unsigned r = rndn(s, 3);

				*in[t] = r == 0 ? old.a : r == 1 ? old.b : rndn(s, NV + i);
			} else if (*in[t] > NV + j) {
				(*in[t])--;
			}
		}
		c->g[i] = g;
	}
	c->k--;
}

/* Add a gate that nothing reads, somewhere before the output. */
static void insert_gate(struct circ *c, struct rng *s)
{
	int p = rndn(s, c->k);

	for (int i = c->k; i > p; i--) {
		struct gene g = c->g[i - 1];

		if (g.a >= NV + p)
			g.a++;
		if (g.b >= NV + p)
			g.b++;
		c->g[i] = g;
	}
	c->g[p].op = random_op(s);
	random_operands(&c->g[p], p, s);
	c->k++;
}

static void start(struct circ *c, struct rng *s)
{
	if (nseeds) {
		*c = seeds[rndn(s, nseeds)];
		while (c->k > NK)
			drop_gate(c, rndn(s, c->k), s);
		while (c->k < NK)
			insert_gate(c, s);
		return;
	}
	c->k = NK;
	for (int i = 0; i < NK; i++) {
		c->g[i].op = random_op(s);
		random_operands(&c->g[i], i, s);
	}
}

/* Returns the mask of gates it touched. */
static uint64_t mutate(struct circ *c, struct rng *s)
{
	int n = 1 + rndn(s, 3);
	uint64_t touched = 0;

	while (n--) {
		int i = rndn(s, NK);
		struct gene *g = &c->g[i];

		touched |= 1ull << i;
		switch (rndn(s, 5)) {
		case 0:
			if (ALLOW_NOT)
				g->op = (g->op + 1 + rndn(s, 2)) % 3;
			else
				g->op ^= 1;
			break;
		case 1:
		case 2:
			g->a = rndn(s, NV + i);
			break;
		default:
			g->b = rndn(s, NV + i);
			break;
		}
	}
	return touched;
}

/* Mask of the gates the output depends on. */
static uint64_t active_gates(const struct circ *c)
{
	uint64_t on = 1ull << (NK - 1);

	for (int i = NK - 1; i >= 0; i--) {
		struct gene g = c->g[i];

		if (!((on >> i) & 1))
			continue;
		if (g.a >= NV)
			on |= 1ull << (g.a - NV);
		if (!(ALLOW_NOT && g.op == OP_NOT) && g.b >= NV)
			on |= 1ull << (g.b - NV);
	}
	return on;
}

/* Whether some gate in "on" is a NOT of a gate, and none is a NOT of a NOT. */
static int not_gate_met(const struct circ *c, uint64_t on)
{
	int met = 0;

	for (; on; on &= on - 1) {
		struct gene g = c->g[__builtin_ctzll(on)];

		if (g.op != OP_NOT || g.a < NV)
			continue;
		if (c->g[g.a - NV].op == OP_NOT)
			return 0;
		met = 1;
	}
	return met;
}

struct result {
	volatile int found;
	struct circ win;
	int fewest;
	double t0, t_found, limit;
	unsigned long long evals, restarts;
};

static __attribute__((always_inline)) inline void
search(const struct table *t, const int W, const int weighted, struct result *r, uint64_t seed)
{
	const long patience = weighted ? RESTART_WEIGHTED : RESTART_FULL;
	struct circ par, best, kid;
	uint32_t wt[MAXROWS];
	unsigned long long evals = 0, restarts = 0;
	int fewest = MAXROWS;
	/* Wire values; the first "valid" gates hold the parent's values. */
	uint64_t v[MAXV + MAXK][MAXW];
	int valid;

	load_inputs(t, W, v);

	struct rng rg;

	rng_init(&rg, seed);

	while (!r->found && omp_get_wtime() - r->t0 < r->limit) {
		uint64_t pd[MAXW], bd[MAXW] = { 0 }, kd[MAXW];
		int pn, bn = 0;
		int pbad, bbad = 0;	/* the +notgate demand is unmet */
		long ps, idle = 0, penalty = NOT_PENALTY;

		restarts++;
		start(&par, &rg);
		for (int i = 0; i < MAXROWS; i++)
			wt[i] = 1;
		pn = eval_from(&par, t, W, NK, 0, v, pd);
		valid = NK;
		uint64_t act = active_gates(&par), bt = 0;

		pbad = NEED_NOT && !not_gate_met(&par, act);
		ps = (weighted ? weigh(pd, wt, W) : pn) + (pbad ? penalty : 0);

		for (unsigned long gen = 1; idle < patience; gen++) {
			long bs = 0;

			if (!pn && !pbad) {
#pragma omp critical
				if (!r->found) {
					r->win = par;
					r->t_found = omp_get_wtime() - r->t0;
					r->found = 1;
				}
				break;
			}
			for (int l = 0; l < LAMBDA; l++) {
				kid.k = NK;
				memcpy(kid.g, par.g, NK * sizeof(kid.g[0]));
				uint64_t touched = mutate(&kid, &rg);
				const uint64_t *d = pd;
				long ks = ps;
				int kn = pn;
				int kbad = pbad;

				/* a change to unused gates only cannot change the output */
				if (touched & act) {
					/* gates before the first touched one are the parent's */
					int first = __builtin_ctzll(touched);

					kn = eval_from(&kid, t, W, NK, first < valid ? first : valid, v, kd);
					valid = first;
					if (NEED_NOT)
						kbad = !not_gate_met(&kid, active_gates(&kid));
					ks = (weighted ? weigh(kd, wt, W) : kn) +
					     (kbad ? penalty : 0);
					d = kd;
				}
#ifdef CHECK_INCR
				check_child(&kid, t, W, d, kn);
				if (NEED_NOT && kbad != !not_gate_met(&kid, active_gates(&kid)))
					abort();
#endif
				if (!l || ks <= bs) {
					best = kid;
					bs = ks;
					bn = kn;
					bbad = kbad;
					bt = touched;
					memcpy(bd, d, sizeof(bd[0]) * W);
				}
			}
			evals += LAMBDA;
			idle++;
			if (bs <= ps) {		/* equal scores drift */
				/* progress is fewer wrong rows, whatever their weights */
				if (bn + (bbad ? NOT_PENALTY : 0) < pn + (pbad ? NOT_PENALTY : 0))
					idle = 0;
				par = best;
				if (bt & act)
					act = active_gates(&par);
				if (__builtin_ctzll(bt) < valid)
					valid = __builtin_ctzll(bt);
				ps = bs;
				pn = bn;
				pbad = bbad;
				memcpy(pd, bd, sizeof(bd[0]) * W);
				if (!pbad && pn < fewest)
					fewest = pn;
			}
			if (weighted && gen % STALL == 0 && (pn || pbad)) {
				for (int w = 0; w < W; w++)
					for (uint64_t d = pd[w]; d; d &= d - 1)
						wt[64 * w + __builtin_ctzll(d)]++;
				penalty += pbad;
				ps = weigh(pd, wt, W) + (pbad ? penalty : 0);
			}
			if (!(gen & 1023) && (r->found || omp_get_wtime() - r->t0 >= r->limit))
				break;
		}
	}
	rng_close(&rg);
#pragma omp critical
	{
		r->evals += evals;
		r->restarts += restarts;
		if (fewest < r->fewest)
			r->fewest = fewest;
	}
}

/* One copy of the search per word count, so the row loops are unrolled. */
static void dispatch(const struct table *t, int weighted, struct result *r, uint64_t s)
{
#ifdef CGP_K
	(void)weighted;
	search(t, CGP_W, CGP_MODE != MODE_FULL, r, s);
#else
	switch (t->W) {
	case 1: search(t, 1, weighted, r, s); break;
	case 2: search(t, 2, weighted, r, s); break;
	case 4: search(t, 4, weighted, r, s); break;
	default: search(t, MAXW, weighted, r, s); break;
	}
#endif
}

/* Keep only the gates the output depends on; the output stays last. */
static void prune(struct circ *c)
{
	int used[MAXV + MAXK] = { 0 }, map[MAXV + MAXK], k = 0;

	used[nv + c->k - 1] = 1;
	for (int i = c->k - 1; i >= 0; i--) {
		if (!used[nv + i])
			continue;
		used[c->g[i].a] = 1;
		if (c->g[i].op != OP_NOT)
			used[c->g[i].b] = 1;
	}
	for (int i = 0; i < nv; i++)
		map[i] = i;
	for (int i = 0; i < c->k; i++) {
		if (!used[nv + i])
			continue;
		struct gene g = c->g[i];

		g.a = map[g.a];
		g.b = g.op == OP_NOT ? 0 : map[g.b];
		map[nv + i] = nv + k;
		c->g[k++] = g;
	}
	c->k = k;
}

static void die(const char *what, const char *arg)
{
	fprintf(stderr, "cgp: %s: %s\n", what, arg);
	exit(2);
}

/* Seed format: [["and", [a, b]], ["not", [a]], ...], output last. */
static void read_seed(const char *path)
{
	static char buf[8192];
	struct circ *c = &seeds[nseeds];
	FILE *fp = fopen(path, "r");
	size_t len;
	char *p = buf;

	if (!fp || nseeds >= MAXSEED)
		die("cannot read seed", path);
	len = fread(buf, 1, sizeof(buf) - 1, fp);
	buf[len] = 0;
	fclose(fp);
	c->k = 0;
	while ((p = strchr(p, '"'))) {
		int op, a, b = 0, used = 0;

		for (op = 0; op < 3; op++) {
			size_t n = strlen(opname[op]);

			if (!strncmp(p + 1, opname[op], n) && p[1 + n] == '"')
				break;
		}
		if (op == 3 || (op == OP_NOT && !allow_not) || c->k >= MAXK)
			die("bad seed (unknown or disallowed gate, or too long)", path);
		p = strchr(p + 1, '"') + 1;
		if (sscanf(p, " , [ %d%n", &a, &used) != 1 || !used)
			die("bad seed", path);
		p += used;
		if (op != OP_NOT) {
			used = 0;
			if (sscanf(p, " , %d%n", &b, &used) != 1 || !used)
				die("bad seed", path);
			p += used;
		}
		if (a < 0 || b < 0 || a >= nv + c->k || b >= nv + c->k)
			die("bad seed wire", path);
		c->g[c->k++] = (struct gene){ op, a, b };
	}
	if (c->k < (need_not ? 1 : K))
		die("seed has fewer than K gates", path);
	nseeds++;
}

static void parse_target(const char *spec)
{
	int n, t, used = 0;

	if (sscanf(spec, "thr:%d:%d%n", &n, &t, &used) == 2 && !spec[used]) {
		if (n < 2 || n > MAXV)
			die("input count out of range", spec);
		nv = n;
		for (unsigned x = 0; x < (1u << nv); x++)
			truth[x] = __builtin_popcount(x) >= t;
		return;
	}
	if (sscanf(spec, "tt:%d:%n", &n, &used) == 1 && used) {
		const char *hex = spec + used;
		size_t len = strlen(hex);

		if (n < 2 || n > MAXV || !len || strspn(hex, "0123456789abcdefABCDEF") != len ||
		    len > ((1u << n) + 3) / 4)
			die("bad truth table", spec);
		nv = n;
		for (size_t i = 0; i < len; i++) {
			char ch = hex[len - 1 - i];
			int d = ch <= '9' ? ch - '0' : (ch | 32) - 'a' + 10;

			for (int j = 0; j < 4 && 4 * i + j < (1u << nv); j++)
				truth[4 * i + j] = (d >> j) & 1;
		}
		return;
	}

	int edge[MAXE][2], ne = 0;
	const char *p = spec;

	while (*p) {
		int a, b;

		if (sscanf(p, "%d-%d%n", &a, &b, &used) != 2 || a < 0 || b < 0 ||
		    a >= MAXV || b >= MAXV || a == b || ne >= MAXE)
			die("bad target", spec);
		edge[ne][0] = a;
		edge[ne++][1] = b;
		if (a >= nv)
			nv = a + 1;
		if (b >= nv)
			nv = b + 1;
		p += used;
		if (*p == ',' || *p == '_')
			p++;
	}
	if (!ne)
		die("bad target", spec);
	for (unsigned x = 0; x < (1u << nv); x++)
		for (int i = 0; i < ne; i++)
			truth[x] |= (x >> edge[i][0]) & (x >> edge[i][1]) & 1;
}

static void add_row(struct table *t, unsigned x)
{
	int r = t->nrows++;

	for (int i = 0; i < nv; i++)
		t->in[i][r / 64] |= (uint64_t)((x >> i) & 1) << (r % 64);
	t->tgt[r / 64] |= (uint64_t)truth[x] << (r % 64);
	t->valid[r / 64] |= 1ull << (r % 64);
}

static void finish(struct table *t)
{
	t->W = 1;
	while (64 * t->W < t->nrows)
		t->W *= 2;
}

static int monotone(void)
{
	for (unsigned x = 0; x < (1u << nv); x++)
		for (int i = 0; i < nv; i++)
			if (truth[x] && !truth[x | (1u << i)])
				return 0;
	return 1;
}

static void build_tables(void)
{
	for (unsigned x = 0; x < (1u << nv); x++) {
		int edge = 1;

		add_row(&all, x);
		/* minimal true row, or maximal false row */
		for (int i = 0; i < nv; i++) {
			unsigned y = x ^ (1u << i);

			if (((x >> i) & 1) == truth[x] && truth[y] == truth[x])
				edge = 0;
		}
		if (edge)
			add_row(&crit, x);
	}
	finish(&all);
	finish(&crit);
}

/* Sets allow_not and need_not from the suffix and returns the scoring mode. */
static int parse_mode(const char *arg)
{
	static const char *const name[] = { "full", "weighted", "crit" };
	size_t len = strcspn(arg, "+");

	need_not = !strcmp(arg + len, "+notgate");
	allow_not = need_not || !strcmp(arg + len, "+not");
	if (arg[len] && !allow_not)
		die("bad mode", arg);
	for (int m = 0; m < 3; m++)
		if (strlen(name[m]) == len && !strncmp(arg, name[m], len))
			return m;
	die("bad mode", arg);
	return 0;
}

int main(int argc, char **argv)
{
	int flags = argc == 5 && !strcmp(argv[1], "--flags");

	if (!flags && argc < 7) {
		fprintf(stderr, "usage: %s TARGET K SECONDS THREADS OUT.json full|weighted|crit[+not|+notgate] [SEED.json...]\n"
			"       %s --flags TARGET K MODE\n", argv[0], argv[0]);
		return 2;
	}
	parse_target(argv[1 + flags]);
	build_tables();
	K = atoi(argv[2 + flags]);

	const char *modearg = argv[flags ? 4 : 6];
	int mode = parse_mode(modearg);
	int use_crit = mode == MODE_CRIT;
	int weighted = mode != MODE_FULL;

	if (K < 1 || K > MAXK)
		die("bad gate count", argv[2 + flags]);
	if (use_crit && (allow_not || !monotone()))
		die("crit needs a monotone target and no NOT gates", modearg);

	const struct table *t = use_crit ? &crit : &all;

	if (flags) {
		printf("-DCGP_NV=%d -DCGP_K=%d -DCGP_W=%d -DCGP_NOT=%d -DCGP_NOTGATE=%d -DCGP_MODE=%d\n",
		       nv, K, t->W, allow_not, need_not, mode);
		return 0;
	}
#ifdef CGP_K
	if (nv != CGP_NV || K != CGP_K || t->W != CGP_W || allow_not != CGP_NOT ||
	    need_not != CGP_NOTGATE || mode != CGP_MODE)
		die("this binary was built for another task shape", modearg);
#endif

	double limit = atof(argv[3]);
	int threads = atoi(argv[4]);
	const char *out = argv[5];

	if (threads < 1)
		die("bad thread count", argv[4]);
	for (int i = 7; i < argc; i++)
		read_seed(argv[i]);

	static struct result r;

#ifdef CGP_RNG_AES
	if (!gcry_check_version(NULL))
		die("libgcrypt initialisation failed", "");
	gcry_control(GCRYCTL_DISABLE_SECMEM, 0);
	gcry_control(GCRYCTL_INITIALIZATION_FINISHED, 0);
#endif
	r.fewest = MAXROWS;
	r.limit = limit;
	r.t0 = omp_get_wtime();

	const char *fixed = getenv("CGP_SEED");
	uint64_t base = fixed ? strtoull(fixed, NULL, 0) * 0xd1342543de82ef95ull + 1
			      : (uint64_t)(r.t0 * 1e6);

#pragma omp parallel num_threads(threads)
	dispatch(t, weighted, &r,
		 (0x9e3779b97f4a7c15ull * (omp_get_thread_num() + 1)) ^ base);

	double secs = omp_get_wtime() - r.t0;

	printf("mode=%s k=%d seeds=%d threads=%d secs=%.1f gens/s=%.4g restarts=%llu fewest_wrong_rows=%d/%d\n",
	       argv[6], K, nseeds, threads, secs, r.evals / LAMBDA / secs, r.restarts,
	       r.found ? 0 : r.fewest, t->nrows);
	if (!r.found) {
		printf("timeout\n");
		return 1;
	}
	prune(&r.win);

	uint64_t diff[MAXW];

	if (eval(&r.win, &all, all.W, r.win.k, diff) ||
	    (need_not && !not_gate_met(&r.win, ~0ull >> (64 - r.win.k)))) {
		printf("internal error: circuit is wrong on the full truth table or lacks the NOT\n");
		return 2;
	}

	FILE *fp = fopen(out, "w");

	if (!fp)
		die("cannot write", out);
	fprintf(fp, "[");
	for (int i = 0; i < r.win.k; i++) {
		struct gene g = r.win.g[i];

		fprintf(fp, "%s[\"%s\", [%d", i ? ", " : "", opname[g.op], g.a);
		if (g.op != OP_NOT)
			fprintf(fp, ", %d", g.b);
		fprintf(fp, "]]");
	}
	fprintf(fp, "]\n");
	fclose(fp);
	printf("found after %.3f s: %d gates, verified on all inputs, written to %s\n",
	       r.t_found, r.win.k, out);
	return 0;
}
