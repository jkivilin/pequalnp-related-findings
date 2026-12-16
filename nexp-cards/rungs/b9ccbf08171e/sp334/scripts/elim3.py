#!/usr/bin/env python3
"""elim.py with the refined span bound.

The radical R of B_ij is an F_X-subspace containing u_i (L5), so u_i F_X lies in R. All nonzero-row
vectors u_k lie in W = u_i span(F_E : E in E1), and their images span K/R, so
  rank B_ij <= dim W - dim(W n u_i F_X) = dim span(F_E) - dim span(F_gcd(E,X))
(cyclic F2[x]/(x^n - 1)-module: span of F_E is ker of lcm(x^E - 1), meet with ker(x^X - 1) is ker of the gcd).
Same on the u_j side. Checked numerically in test_spanbound.py.
Usage: python3 -I elim3.py N [N ...]   or   python3 -I elim3.py --range A B
"""
import sys, os
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elim import patterns_with, bound_for_label  # noqa: E402
from subfield_span import dim_span  # noqa: E402


def bound3(X, pats):
    res = bound_for_label(X, pats)
    if res[0] is None:
        return None
    fl, types = res[0], res[1]
    E1 = set(t[0] for t in types)
    E2 = set(t[1] for t in types)
    b1 = dim_span(E1) - dim_span({gcd(E, X) for E in E1})
    b2 = dim_span(E2) - dim_span({gcd(E, X) for E in E2})
    return min(fl, b1, b2), fl, b1, b2


def run(n, verbose=True):
    labels = [d for d in range(2, n) if n % d == 0 and n // d >= 3]
    rnd = 0
    while True:
        pats = patterns_with(n, labels)
        rnd += 1
        if not pats:
            print(f"n={n}: ALL ELIMINATED after {rnd - 1} rounds", flush=True)
            return []
        removed = []
        for X in sorted(set(x for f in pats for x in f), reverse=True):
            b = bound3(X, pats)
            if verbose:
                print(f"   n={n} round {rnd} label {X}: bound {b[0]} (flow {b[1]}, span {b[2]}, {b[3]})"
                      f" vs {2 * X}", flush=True)
            if b[0] < 2 * X:
                removed.append(X)
        used = set(x for f in pats for x in f)
        newlabels = [d for d in labels if d in used and d not in removed]
        if verbose:
            print(f"n={n} round {rnd}: {len(labels)} labels, {len(pats)} patterns, removed {sorted(removed)}",
                  flush=True)
        if newlabels == labels:
            print(f"n={n}: FIXPOINT, surviving labels {labels}, {len(pats)} patterns", flush=True)
            return pats
        labels = newlabels


if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--range':
        a, b = int(args[1]), int(args[2])
        bad = []
        for n in range(a, b + 1):
            if run(n, verbose=False):
                bad.append(n)
        print(f"# not eliminated: {bad}")
    else:
        for a in args:
            run(int(a))
