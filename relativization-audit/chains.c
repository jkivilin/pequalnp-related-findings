/* Exact circuit sizes of all 4-variable Boolean functions over the full binary basis B2 (negations free, as usual),
   up to a size limit, and the same with ONE gate allowed to be an arbitrary function of three earlier nodes.
   Functions are 16-bit truth tables normalised to value 0 at input 0000 (a function and its complement cost the same).
   usage: chains SMAX2 SMAX3 PART NPARTS -> writes size2.PART.bin and size3.PART.bin: one byte per normalised function
   (index = table >> 1), the least size found by this part, 255 if none. The parts split the first gate; take the minimum. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char best2[32768], best3[32768];
static unsigned short node[16];
static int smax;
static unsigned char *best;
static int special_allowed;
static int part, nparts, topc;
static void mark(unsigned short f, int size){ if (best[f >> 1] > size) best[f >> 1] = (unsigned char)size; }
static void dfs(int n, int size, int used_special){
    /* n = number of nodes so far (4 inputs + gates), size = number of gates so far */
    int last = (size + 1 == smax);
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++){
        unsigned short a = node[i], b = node[j];
        unsigned short r[5] = { (unsigned short)(a & b), (unsigned short)(a & ~b), (unsigned short)(~a & b), (unsigned short)(a | b), (unsigned short)(a ^ b) };
        for (int o = 0; o < 5; o++){
            unsigned short f = r[o]; if (f == 0) continue;
            int dup = 0; for (int q = 0; q < n; q++) if (node[q] == f){ dup = 1; break; }
            if (dup) continue;
            mark(f, size + 1);
            if (size == 0 && (topc++ % nparts) != part) continue;
            if (!last){ node[n] = f; dfs(n + 1, size + 1, used_special); }
        }
    }
    if (special_allowed && !used_special){
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int k = j + 1; k < n; k++){
            unsigned short a = node[i], b = node[j], c = node[k];
            /* minterms of (a,b,c): index 4a+2b+c; the function is normalised, so minterm 000 is excluded */
            unsigned short m[8];
            for (int t = 0; t < 8; t++) m[t] = (unsigned short)(((t & 4) ? a : ~a) & ((t & 2) ? b : ~b) & ((t & 1) ? c : ~c));
            for (int g = 1; g < 128; g++){
                unsigned short f = 0;
                for (int t = 1; t < 8; t++) if (g & (1 << (t - 1))) f |= m[t];
                if (f == 0) continue;
                int dup = 0; for (int q = 0; q < n; q++) if (node[q] == f){ dup = 1; break; }
                if (dup) continue;
                mark(f, size + 1);
                if (size == 0 && (topc++ % nparts) != part) continue;
                if (!last){ node[n] = f; dfs(n + 1, size + 1, 1); }
            }
        }
    }
}
int main(int argc, char **argv){
    int s2 = atoi(argv[1]), s3 = atoi(argv[2]); part = atoi(argv[3]); nparts = atoi(argv[4]); char fn[64];
    unsigned short var[4] = {0xAAAA, 0xCCCC, 0xF0F0, 0xFF00};
    memset(best2, 255, sizeof best2); memset(best3, 255, sizeof best3);
    for (int v = 0; v < 4; v++){ node[v] = var[v]; best2[var[v] >> 1] = 0; best3[var[v] >> 1] = 0; }
    best2[0] = 0; best3[0] = 0;
    best = best2; special_allowed = 0; smax = s2; topc = 0; if (s2 > 0) dfs(4, 0, 0);
    best = best3; special_allowed = 1; smax = s3; topc = 0; if (s3 > 0) dfs(4, 0, 0);
    sprintf(fn, "size2.%d.bin", part); FILE *f = fopen(fn, "wb"); fwrite(best2, 1, 32768, f); fclose(f);
    sprintf(fn, "size3.%d.bin", part); f = fopen(fn, "wb"); fwrite(best3, 1, 32768, f); fclose(f);
    int h2[10] = {0}, h3[10] = {0};
    for (int i = 0; i < 32768; i++){ h2[best2[i] > 8 ? 9 : best2[i]]++; h3[best3[i] > 8 ? 9 : best3[i]]++; }
    printf("B2 sizes (normalised functions):");
    for (int i = 0; i < 10; i++) printf(" %d", h2[i]);
    printf("\nwith one fan-in-3 gate:");
    for (int i = 0; i < 10; i++) printf(" %d", h3[i]);
    printf("\n");
    return 0;
}
