#!/usr/bin/env python3
"""SP469: exhaustive search for a configuration 47_7 with an automorphism of order 7, in the only orbit structure that survives the by-hand analysis (NOTES.md, Section 4):
5 fixed points, 6 long point orbits (Z7 each), 5 fixed blocks = the point orbits 1..5, 5 long block orbits B_i = {inf_i} + {(j, a_ij) : j = 1..6}, and one long block orbit
C = {(j, c_j) : j = 1..5} + {(6, u), (6, v)}.
Conditions: (i) for i != i' the six differences a_ij - a_i'j are pairwise distinct; (iii) for every i the seven values c_j - a_ij (j <= 5), u - a_i6, v - a_i6 are pairwise distinct.
Normalisation: a_1j = 0 for all j (shift the point orbits) and a_i1 = 0 (shift the base blocks). Every solution found is expanded to 47 blocks and re-checked by plain counting."""
import itertools, sys
rows2 = [(0,) + p for p in itertools.permutations(range(1, 7), 5)]     # a_i with a_i1 = 0 and six distinct entries (distinct from row 1 = zeros means: injective)
def compat(a, b): return len({(x - y) % 7 for x, y in zip(a, b)}) == 6
count = [0]; first = [None]; nodes = [0]; fams = [0]
def expand(A, c, u, v):
    P = lambda j, a: 5 + 7 * j + a % 7            # points: 0..4 fixed, then orbit j (0..5) x Z7
    B = [[P(j, a) for a in range(7)] for j in range(5)]
    for i in range(5):
        for t in range(7): B.append([i] + [P(j, A[i][j] + t) for j in range(6)])
    for t in range(7): B.append([P(j, c[j] + t) for j in range(5)] + [P(5, u + t), P(5, v + t)])
    return B
def check(B): return len(B) == 47 and all(len(set(b)) == 7 for b in B) and all(len(set(B[i]) & set(B[j])) <= 1 for i in range(47) for j in range(i + 1, 47))
def finish(A):
    for c in itertools.product(range(7), repeat=5):
        if len(set(c)) < 5: continue                 # against row 1 (zeros) the values c_j must be distinct
        for u in range(7):
            for v in range(u + 1, 7):
                if all(len({(c[j] - a[j]) % 7 for j in range(5)} | {(u - a[5]) % 7, (v - a[5]) % 7}) == 7 for a in A):
                    count[0] += 1
                    if first[0] is None:
                        B = expand(A, c, u, v); first[0] = (A, c, u, v, check(B), B)
def dfs(A, start):
    nodes[0] += 1
    if len(A) == 5: fams[0] += 1; finish(A); return
    for k in range(start, len(rows2)):
        r = rows2[k]
        if all(compat(r, a) for a in A): dfs(A + [r], k + 1)
dfs([(0,) * 6], 0)
print('candidate rows', len(rows2), '| search nodes', nodes[0], '| families of 5 compatible rows', fams[0], '| solutions (normalised, rows 2..5 in increasing order)', count[0])
if first[0]:
    A, c, u, v, ok, B = first[0]; print('first: A =', A, 'c =', c, 'u, v =', u, v, '| recheck of the 47 blocks:', ok); print('BLOCKS', B)
