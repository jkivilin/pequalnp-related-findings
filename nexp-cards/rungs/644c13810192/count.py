#!/usr/bin/env python3
"""Project 270 rung 4, card 644c13810192 (self-contained; python3 -I count.py).  The cell count of the oracle
construction: at stage m at most m programs, each forcing at most max(1, 2^(m-1)) paths of at most 4^m queries.
A row of length n has Q = 2^(3n + 4*ceil(log2 n)) cells and can receive commitments from stages m <= n only.
Checks that the cumulative commitments stay below Q/3 for 2 <= n <= 400, and the same with the smaller budget
2^(3n + ceil(log2 n) + 1)."""
def clog2(x): return (x - 1).bit_length()
bad1 = bad2 = 0; cum = 0
for n in range(1, 401):
    cum += n * max(1, 2 ** (n - 1)) * 4 ** n
    if n >= 2:
        bad1 += not (3 * cum < 2 ** (3 * n + 4 * clog2(n)))
        bad2 += not (3 * cum < 2 ** (3 * n + clog2(n) + 1))
print(f"n = 2..400: commitments >= Q/3 in {bad1} cases with 3n+4ceil(log2 n) coins, {bad2} cases with 3n+ceil(log2 n)+1 coins")
print("n = 1:", 3 * 1 * 1 * 4, "vs", 2 ** 3, "(fails; the construction starts at n = 2)")
