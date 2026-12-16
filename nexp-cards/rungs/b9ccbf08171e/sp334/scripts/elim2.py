#!/usr/bin/env python3
"""Refinement of elim.py by the child card's 'largest degree' choice.

If T != 0, let X* be the largest label (in a fixed total order 'key', default the degree itself) over all
pairs in nonzero 4-sets.  Every nonzero 4-set then uses only labels with key <= key(X*), and a pair of
label X* lies in one.  So X* must survive the elim.py fixpoint run on the label set {Y : key(Y) <= key(X*)}.
If no label survives its own restricted run, T = 0.  Labels are first reduced by the plain elim.py fixpoint.
Usage: python3 -I elim2.py N [N ...] [--key deg|omega|rev]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elim import patterns_with, bound_for_label  # noqa: E402


def fixpoint(n, labels):
    labels = list(labels)
    while True:
        pats = patterns_with(n, labels)
        if not pats:
            return [], []
        used = set(x for f in pats for x in f)
        removed = set(X for X in used if bound_for_label(X, pats)[0] < 2 * X)
        new = [d for d in labels if d in used and d not in removed]
        if new == labels:
            return labels, pats
        labels = new


def omega(d):
    c, p = 0, 2
    while p * p <= d:
        while d % p == 0:
            d //= p
            c += 1
        p += 1
    return c + (1 if d > 1 else 0)


def decide(n, keyname='deg', verbose=True):
    key = {'deg': lambda d: (d,), 'omega': lambda d: (omega(d), d), 'rev': lambda d: (-d,)}[keyname]
    labels0 = [d for d in range(2, n) if n % d == 0 and n // d >= 3]
    L, pats = fixpoint(n, labels0)
    if not L:
        if verbose:
            print(f"n={n}: eliminated by plain fixpoint")
        return []
    cands = []
    for Xs in sorted(L, key=key, reverse=True):
        sub = [Y for Y in L if key(Y) <= key(Xs)]
        L2, pats2 = fixpoint(n, sub)
        alive = Xs in L2
        if alive:
            cands.append(Xs)
        if verbose:
            print(f"   n={n} max-label candidate {Xs}: {'SURVIVES' if alive else 'dies'}"
                  f" (restricted fixpoint keeps {len(L2)} labels, {len(pats2)} patterns)", flush=True)
    if verbose:
        print(f"n={n} key={keyname}: possible maximal labels {cands}" + ("  => T = 0" if not cands else ""))
    return cands


if __name__ == '__main__':
    keyname = 'deg'
    args = sys.argv[1:]
    if '--key' in args:
        keyname = args[args.index('--key') + 1]
        args = [a for a in args if a not in ('--key', keyname)]
    for a in args:
        decide(int(a), keyname)
