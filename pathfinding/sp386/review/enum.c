/* Exhaustive AIG enumeration with free inversion, 4 inputs, up to K gates.
 * best[t] = least gates of any gate computing t or ~t (or input literal = 0).
 * Symmetry: gate i+1 uses gate i, or its (b,a) pair is colex-greater than gate i's. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint16_t node[32];
static int pa_[32], pb_[32], pp_[32];
static unsigned char best[65536];
static int K;
static void rec(int g) {               /* g = number of nodes so far (4 + gates) */
    int k = g - 4;
    if (k == K) return;
    for (int b = 1; b < g; b++)
        for (int a = 0; a < b; a++) {
            for (int pol = 0; pol < 4; pol++) {
            if (k > 0) {
                int prev = g - 1;
                if (a != prev && b != prev) {
                    long key = (long)b * 4096 + a * 8 + pol, pk = (long)pb_[prev] * 4096 + pa_[prev] * 8 + pp_[prev];
                    if (key <= pk) continue;
                }
            }
                uint16_t x = node[a] ^ ((pol & 1) ? 0xFFFF : 0);
                uint16_t y = node[b] ^ ((pol & 2) ? 0xFFFF : 0);
                uint16_t t = x & y;
                int c = k + 1, dup = (t == 0 || t == 0xFFFF);
                for (int u = 0; u < g && !dup; u++) dup = (node[u] == t || node[u] == (uint16_t)~t);
                if (dup) continue;
                if (best[t] > c) { best[t] = c; best[(uint16_t)~t] = c; }
                node[g] = t; pa_[g] = a; pb_[g] = b; pp_[g] = pol;
                rec(g + 1);
            }
        }
}
int main(int argc, char **argv) {
    K = atoi(argv[1]);
    memset(best, 255, sizeof best);
    uint16_t in[4] = {0xAAAA, 0xCCCC, 0xF0F0, 0xFF00};
    for (int i = 0; i < 4; i++) { node[i] = in[i]; best[in[i]] = 0; best[(uint16_t)~in[i]] = 0; }
    rec(4);
    FILE *f = fopen(argv[2], "wb");
    fwrite(best, 1, sizeof best, f);
    fclose(f);
    long h[256] = {0};
    for (int t = 1; t < 65535; t++) h[best[t]]++;
    for (int i = 0; i < 256; i++) if (h[i]) printf("%d:%ld ", i == 255 ? -1 : i, h[i]);
    printf("\n");
    return 0;
}
