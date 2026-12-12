#!/usr/bin/env python3
"""Exhaustive small check of the orbit decoder (project 123).

Tapes have r bits, a table H is an ordered list of q tapes.  f is ANY function of r bits (the
class of circuits is replaced by all functions; the header then costs 2^r bits, irrelevant here).
H is bad if for some f and nonzero a: f(h) = 0 for every entry h, and f(h xor a) = 1 for at
least 2q/3 of the entries.
Decoder on (f, a, reps, bits): reps are q values with the pivot bit (lowest set bit of a)
cleared; for each, evaluate f at x and x xor a; mixed -> output the zero endpoint; both zero ->
consume the next of floor(q/3) orientation bits; both one or underflow -> the all-zero table.
Checked exhaustively: image(decoder) = {bad tables} union {all-zero table}, i.e.
  - every bad table is an output, and
  - every output other than the failure table is bad;
and the input is shorter than the output by q - floor(q/3) bits (header aside)."""
import itertools, sys

def run(r, q):
    R = 1 << r; nb = q // 3
    tables = list(itertools.product(range(R), repeat=q))
    bad = set(); image = set(); fail = tuple([0] * q)
    for f in range(1 << R):
        fv = [(f >> x) & 1 for x in range(R)]
        zeros = [x for x in range(R) if not fv[x]]
        for a in range(1, R):
            piv = a & -a
            # bad tables for this (f, a)
            for H in itertools.product(zeros, repeat=q):
                if 3 * sum(fv[h ^ a] for h in H) >= 2 * q: bad.add(H)
            # decoder image for this header
            reps = [x for x in range(R) if not x & piv]
            for rp in itertools.product(reps, repeat=q):
                kinds = [(fv[x], fv[x ^ a]) for x in rp]
                if any(k == (1, 1) for k in kinds) or sum(k == (0, 0) for k in kinds) > nb:
                    image.add(fail); continue
                for bits in itertools.product((0, 1), repeat=nb):
                    out = []; j = 0
                    for x, k in zip(rp, kinds):
                        if k == (0, 1): out.append(x)
                        elif k == (1, 0): out.append(x ^ a)
                        else: out.append(x ^ a if bits[j] else x); j += 1
                    image.add(tuple(out))
    assert image == bad | {fail}, (r, q)
    return len(tables), len(bad), len(image)

for r, q in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3)):
    n, b, im = run(r, q)
    print(f"r = {r}, q = {q}: {n} tables, {b} bad; image = bad + failure table ({im} tables, asserted); "
          f"input shorter by {q - q // 3} bits; {n - im} non-images")
