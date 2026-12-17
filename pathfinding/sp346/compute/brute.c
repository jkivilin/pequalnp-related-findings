/* Independent brute force for HasBinarySize: enumerate every gate list of length <= L over the
 * full binary basis (all 16 ops, every pair a <= b of existing wires, a = b allowed; the 16 ops are
 * closed under swapping arguments, so a <= b loses nothing), output = any wire.
 * Records the least gate count reaching each truth table of n <= 4 inputs (2^n <= 16 rows).
 * The constant false is size 0 (missing wire). Prints "table size" for every table reached.
 * Usage: brute N L
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, L, rows;
static unsigned mask;
static unsigned char best[1 << 16];
static unsigned w[32];

static void rec(int nw, int used) {
    for (int i = 0; i < nw; i++)
        if (best[w[i]] > used) best[w[i]] = used;
    if (used == L) return;
    for (int a = 0; a < nw; a++)
        for (int b = a; b < nw; b++)
            for (int op = 0; op < 16; op++) {
                unsigned A = w[a], B = w[b], r = 0;
                /* op bit (2p+q) = op(p,q) */
                if (op & 1) r |= ~A & ~B;
                if (op & 2) r |= ~A & B;
                if (op & 4) r |= A & ~B;
                if (op & 8) r |= A & B;
                w[nw] = r & mask;
                rec(nw + 1, used + 1);
            }
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); L = atoi(argv[2]);
    rows = 1 << n; mask = (rows == 32) ? 0xffffffffu : ((1u << rows) - 1);
    memset(best, 255, sizeof best);
    best[0] = 0;
    for (int i = 0; i < n; i++) {
        unsigned t = 0;
        for (int r = 0; r < rows; r++) if ((r >> i) & 1) t |= 1u << r;
        w[i] = t;
    }
    rec(n, 0);
    for (unsigned t = 0; t <= mask; t++)
        if (best[t] != 255) printf("%x %d\n", t, best[t]);
    return 0;
}
