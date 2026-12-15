/* Vanishing-flat codimension of a support set S in F_2^m (exact).
 * vc(S) = least c such that some affine flat of codim c in F_2^m is disjoint from S.
 * Test used: vc(S) <= c iff there are linear l_1..l_{c-1} and values a with
 * T = S cap {l_i = a_i} having affine-hull codim >= c (T empty counts as codim infinity).
 * Input lines: "m hexword" (bit x of the word = value at x). Output: "vc" or ">cmax".
 * Usage: s4_vc cmax < words
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int m;
static uint32_t S[1 << 16];
static int ns;

static int hull_dim(const uint32_t *pts, int n)
{
	uint32_t bas[32] = {0};
	int nb = 0;
	for (int i = 1; i < n; i++) {
		uint32_t v = pts[i] ^ pts[0];
		for (int b = m - 1; b >= 0 && v; b--) {
			if (!(v >> b & 1))
				continue;
			if (!bas[b]) {
				bas[b] = v;
				nb++;
				break;
			}
			v ^= bas[b];
		}
	}
	return nb;
}

static int parity(uint32_t x)
{
	return __builtin_parity(x);
}

/* true if some quadrant of S under (ls[0..k-1]) has hull codim >= c (empty counts). */
static int quadrant_test(const uint32_t *ls, int k, int c)
{
	static uint32_t buf[16][1 << 16];
	int cnt[16] = {0};
	for (int i = 0; i < ns; i++) {
		int q = 0;
		for (int j = 0; j < k; j++)
			q |= parity(S[i] & ls[j]) << j;
		buf[q][cnt[q]++] = S[i];
	}
	for (int q = 0; q < (1 << k); q++) {
		if (cnt[q] == 0)
			return 1;
		if (m - hull_dim(buf[q], cnt[q]) >= c)
			return 1;
	}
	return 0;
}

static int vc_le(int c)
{
	uint32_t N = 1u << m, ls[3];
	if (c == 1)
		return m - hull_dim(S, ns) >= 1;
	if (c == 2) {
		for (uint32_t a = 1; a < N; a++) {
			ls[0] = a;
			if (quadrant_test(ls, 1, 2))
				return 1;
		}
		return 0;
	}
	if (c == 3) {
		for (uint32_t a = 1; a < N; a++)
			for (uint32_t b = a + 1; b < N; b++) {
				ls[0] = a;
				ls[1] = b;
				if (quadrant_test(ls, 2, 3))
					return 1;
			}
		return 0;
	}
	if (c == 4) {
		for (uint32_t a = 1; a < N; a++)
			for (uint32_t b = a + 1; b < N; b++)
				for (uint32_t d = b + 1; d < N; d++) {
					if ((a ^ b) == d)
						continue;
					ls[0] = a;
					ls[1] = b;
					ls[2] = d;
					if (quadrant_test(ls, 3, 4))
						return 1;
				}
		return 0;
	}
	return 0;
}

int main(int argc, char **argv)
{
	int cmax = argc > 1 ? atoi(argv[1]) : 3;
	static char hex[1 << 15];
	while (scanf("%d %32767s", &m, hex) == 2) {
		int L = strlen(hex);
		ns = 0;
		for (int i = 0; i < L; i++) {
			char ch = hex[L - 1 - i];
			int v = ch <= '9' ? ch - '0' : ch - 'a' + 10;
			for (int b = 0; b < 4; b++)
				if (v >> b & 1)
					S[ns++] = (uint32_t)(4 * i + b);
		}
		int res = -1;
		for (int c = 1; c <= cmax; c++)
			if (vc_le(c)) {
				res = c;
				break;
			}
		if (res < 0)
			printf(">%d\n", cmax);
		else
			printf("%d\n", res);
		fflush(stdout);
	}
	return 0;
}
