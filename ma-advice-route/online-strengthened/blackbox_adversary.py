#!/usr/bin/env python3
"""Toy run of the counting adversary against query-only procedures
(DONE.md, Proposition 3.1).

A procedure is a deterministic adaptive algorithm: it sees the stage number and
all earlier (zero set, centre) pairs, asks up to Q membership queries about the
current zero set, and prints one point.  It is modelled by a keyed hash, so that
the next query depends on the key, the history and all answers so far.

Adversary at stage i: run every procedure with all answers "in the zero set";
Z_i = {0} + all queries + all outputs.  Then the true runs coincide with the
simulated ones, every output lies in Z_i, and the centre y_i is the first point
with y_i xor h outside Z_j for all j <= i and all h in H_i (H_i = {0} + outputs,
including the selector outputs: earlier centres translated by cheap words).
The script rebuilds every run against the real Z_i and checks all conditions.
"""
import hashlib
import sys


def h(*parts):
    d = hashlib.sha256(repr(parts).encode()).digest()
    return int.from_bytes(d[:8], "big")


def run(key, stage, hist_digest, oracle, r, Q):
    """Run procedure `key`; oracle(x) -> True iff x is in the zero set."""
    answers = []
    queries = []
    for q in range(Q):
        x = h("q", key, stage, hist_digest, tuple(answers), q) % (1 << r)
        queries.append(x)
        answers.append(oracle(x))
    out = h("o", key, stage, hist_digest, tuple(answers)) % (1 << r)
    return queries, out


def main():
    r, P, Q, T = 24, 64, 64, 32       # tape bits, procedures, queries each, stages
    CHEAP = 8                         # cheap translation words 0..7
    hist = []
    for i in range(T):
        dig = h("hist", tuple((tuple(sorted(z)), y) for z, y in hist))
        Z = {0}
        H = {0}
        for key in range(P):
            qs, out = run(key, i, dig, lambda x: True, r, Q)
            Z.update(qs)
            Z.add(out)
            H.add(out)
        # selector procedures: print an earlier centre, translated by a cheap word
        sel = {yj ^ c for _, yj in hist for c in range(CHEAP)}
        Z |= sel
        H |= sel
        assert len(Z) <= P * (Q + 1) + 1 + CHEAP * len(hist)
        # re-run against the real oracle: same transcript, every output rejected
        for key in range(P):
            qs, out = run(key, i, dig, lambda x: x in Z, r, Q)
            assert out in Z and out in H
        zsets = [z for z, _ in hist] + [Z]
        y = 0
        while any((y ^ t) in z for z in zsets for t in H):
            y += 1
        zmax = P * (Q + 1) + 1 + CHEAP * T
        assert y <= len(zsets) * zmax * len(H)
        hist.append((frozenset(Z), y))
    # final audit of the whole sequence
    for i, (Z, y) in enumerate(hist):
        assert y not in Z
        for j in range(i):
            for c in range(CHEAP):
                assert (hist[j][1] ^ c) in Z          # Z_i swallows the earlier neighbourhoods
                assert (y ^ hist[j][1] ^ c) not in hist[j][0] and (y ^ c) not in hist[j][0]
    print("stages:", T, " procedures:", P, " queries each:", Q, " tape bits:", r)
    print("largest zero set:", max(len(z) for z, _ in hist), " bound:", P * (Q + 1) + 1 + CHEAP * T,
          " density <= 2^%.2f" % (__import__("math").log2(max(len(z) for z, _ in hist)) - r))
    print("largest centre:", max(y for _, y in hist), " (first-fit search)")
    print("all procedures rejected at all stages; all centre conditions hold")


if __name__ == "__main__":
    main()
