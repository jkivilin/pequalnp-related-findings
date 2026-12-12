#!/usr/bin/env python3
"""Parameter arithmetic for project 146 (exact integers; exponents of two).

A1.  Claim 1: with Q = b = 2^(2a), H = 2^(3a), K = 2^(2s+2), log2(lambda) = r - 3a - 6s - 5:
     2 H lambda K = B/4 (B = 2^(r-4s)); H + K + 2 H lambda K <= B; the row threshold
     (Q+1)/log2(lambda) against the prefix-search bound Q/r.
A2.  Claim 2: M = 2^ceil(5a/2), h = floor(n^4/4): log2 of M 2^(s+1) (2^s+1)^(h+1) against r/3, and
     2 H lambda K <= B with log2(lambda) = floor(r/2).
A3.  The storage scheme of DONE.md section 3: bit cells at column sigma*v in GF(2^r), v = (row,
     bit index, bit value).  Checks: the label v fits in r bits; the load of a cell (the
     fraction M*2r/2^r of headers under which it is probed) is below 1/(H lambda); committing
     them raises W by at most (lambda - 1) 2^(b-r) per subset, below 2^b/H; path length
     m(2r+1) <= 2^a with m rows per query; rows served 2^(2a) m against M."""
from math import ceil, floor, log2
for n in (8, 16, 32):
    a = n ** 3; s = n * n; r = n ** 6
    logB = r - 4 * s; logH = 3 * a; logQ = 2 * a
    ll = r - 3 * a - 6 * s - 5
    assert 1 + logH + ll + (2 * s + 2) == logB - 2
    ratio = r / ll
    print(f"n = {n}: A1: 2H*lambda*K = B/4 exactly; rows hidden from (Q+1)/{ll} on, prefix search up to Q/{r}: ratio {ratio:.6f}")
    Mlog = ceil(5 * a / 2); h = n ** 4 // 4
    logK = Mlog + s + 1 + (h + 1) * (s + 1)                 # upper bound, (2^s + 1) <= 2^(s+1)
    ll2 = r // 2
    ok = 1 + logH + ll2 + logK <= logB
    print(f"        A2: log2 K <= {logK} vs r/3 = {r // 3}: {'ok' if logK <= r // 3 else 'NOT ok'}; 2H*lambda*K <= B: {ok}; "
          f"|J| <= (Q+1)/{ll2}; M log2(lambda) > b + 1: {Mlog + log2(ll2) > logQ}")
    label_bits = Mlog + ceil(log2(r)) + 1
    load_log = Mlog + ceil(log2(2 * r)) - r                  # log2 of the fraction of headers probing a given cell
    m_log = a - ceil(log2(2 * r + 1))
    print(f"        A3: label {label_bits} bits <= r = {r}: {label_bits <= r}; cell load fraction 2^{load_log} <= 1/(H lambda) = 2^{-(logH + ll2)}: "
          f"{load_log <= -(logH + ll2)}; W increase (lambda-1) 2^(b-r) <= 2^b/H: {ll2 - r <= -logH}; "
          f"rows per query 2^{m_log}; rows served 2^{logQ + m_log} vs M = 2^{Mlog}: {'all' if logQ + m_log >= Mlog else 'not all'}")
