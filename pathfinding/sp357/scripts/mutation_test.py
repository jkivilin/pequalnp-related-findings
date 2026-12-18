#!/usr/bin/env python3
"""Negative controls: each deliberate mutation of check_sec73 must make a check fail."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import check_sec73 as c

def expect_fail(name, fn):
    try:
        fn()
    except AssertionError:
        print("mutation detected:", name)
        return
    print("MUTATION NOT DETECTED:", name)
    sys.exit(1)

# 1. pin the output by (1,1) instead of (0,1)
orig = c.PIN.copy(); c.PIN[:] = [1, 1]
expect_fail("pin (1,1)", lambda: c.part_a(100)); c.PIN[:] = orig
# 2. equality table broken (allows 0,0,1)
c.EQ3[0, 0, 1] = 1
expect_fail("bad equality table", lambda: c.part_a(200)); c.EQ3[0, 0, 1] = 0
# 3. encoding: z_j = 0 negative names in the positive namespace
orig_encode = c.encode
def bad_encode(h, J, X, Y, z):
    b = orig_encode(h, J, X, Y, z)
    n = 2 ** h; L = 2 * h + 2
    for j in range(n):
        if not z[j]:
            b[(n + j) * L + 1] = 0
    return b
c.encode = bad_encode
expect_fail("negative names without namespace bit", c.part_d); c.encode = orig_encode
# 4. Lemma 7.20 with non-strict order (allows repeated words)
def bad_c():
    h, n = 1, 2
    import itertools
    for u in itertools.product(range(2), repeat=n):
        for v in itertools.product(range(2), repeat=n):
            tot = 0
            for J in itertools.product(range(n), repeat=n):
                for A in itertools.product(range(2), repeat=n):
                    for B in itertools.product(range(2), repeat=n):
                        p = [(A[j], B[j]) for j in range(n)]
                        tot += c.tag(h, J, u, A) * c.tag(h, J, v, B) * int(p[0] <= p[1])
            assert tot == c.dist(list(zip(u, v)))
expect_fail("non-strict order in Lemma 7.20", bad_c)
print("ALL MUTATIONS DETECTED")
