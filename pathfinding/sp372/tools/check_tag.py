#!/usr/bin/env python3
"""Project 372. Exhaustive check of the reduction of Section 4.1 of the OpenAI manuscript
"The matrix multiplication exponent is nine fourths": two list-distinctness tests give the
tagged-permutation tensor.

h = w - 1, N = 2^h. Data: records (j_i, x_i), i < N, with h-bit tag j_i and h-bit payload x_i,
and payloads y_j, j < N. Tag(h, h) = 1 iff i -> j_i is a permutation and x_i = y_{j_i} for all i.
D_w(list of 2N words of 2w bits) = 1 iff the words are pairwise distinct.
Test 1: words (0, j_i, 0^{h+1}) for i < N and (1, j, 0^{h+1}) for j < N.
Test 2: words (j_i, 0, x_i, 0) for i < N; at address j either the reserve word (j, 1, 0^h, 0)
        with weight +1 or the comparison word (j, 0, y_j, 0) with weight -1; signed sum over
        the 2^N selections.
Claim checked, over the integers, for every input: Tag = Test1 * (signed sum of Test 2).
Also: every word has length 2w, and Test 1 alone equals "the tags form a permutation".
h = 1: all 2^6 inputs. h = 2: all 2^8 tag settings for Test 1; the product identity for all
2^24 inputs (for the 232 non-permutation tag settings Test 1 is 0, so the product is 0 = Tag
whatever the second factor; this is used and stated, the second factor is not evaluated there).
Self-contained; run as python3 -I check_tag.py."""
from itertools import product

def bits(v, n):
    return tuple((v >> (n - 1 - k)) & 1 for k in range(n))

def distinct(words):
    return 1 if len(set(words)) == len(words) else 0

def run(h):
    w = h + 1; N = 1 << h; zero = lambda n: (0,) * n
    checked = 0; perms = 0
    for tags in product(range(N), repeat=N):
        words1 = [(0,) + bits(j, h) + zero(h + 1) for j in tags] + \
                 [(1,) + bits(j, h) + zero(h + 1) for j in range(N)]
        assert all(len(u) == 2 * w for u in words1) and len(words1) == 2 * N
        t1 = distinct(words1)
        is_perm = 1 if sorted(tags) == list(range(N)) else 0
        assert t1 == is_perm
        if not is_perm:
            checked += (1 << (2 * h * N))        # Tag = 0 = t1 * anything
            continue
        perms += 1
        for xs in product(range(N), repeat=N):
            first = [bits(tags[i], h) + (0,) + bits(xs[i], h) + (0,) for i in range(N)]
            for ys in product(range(N), repeat=N):
                tag = 1 if all(xs[i] == ys[tags[i]] for i in range(N)) else 0
                total = 0
                for sel in product((0, 1), repeat=N):
                    second = [bits(j, h) + ((1,) + zero(h) + (0,) if sel[j] == 0
                                            else (0,) + bits(ys[j], h) + (0,)) for j in range(N)]
                    words2 = first + second
                    assert all(len(u) == 2 * w for u in words2)
                    sign = -1 if sum(sel) % 2 else 1
                    total += sign * distinct(words2)
                assert total == tag, (tags, xs, ys, total, tag)
                assert t1 * total == tag
                checked += 1
    print(f"h = {h}: w = {w}, N = {N}, inputs covered {checked} = 2^{3 * h * N}"
          f" ({perms} permutation tag settings evaluated in full)")
    assert checked == 1 << (3 * h * N)

run(1)
run(2)
print("ALL OK")
