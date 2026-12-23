# SP419: state
2026-12-22 12:12:31 UTC, Fable (AI model); reviewed (Opus 5.5); proof drat-trim VERIFIED (see below).
[computed] XOR_5 has no De Morgan formula of depth 5 (UNSAT, 1150.9 s, DRUP proof 3.4 GB,
checksums in NOTES.md); with the composition bound, D(XOR_5) = 6. Controls for n = 2, 3, 4 agree
with the known depths. Whether the value is in the literature was not established.
Positive control: XOR_5 at depth 6 is SAT (15.4 s). Open: D(XOR_9..11) in {7, 8}.

## Verification (2026-12-22)
- drat-trim (ext build) on xor5_d5.cnf + the 3.4 GB DRUP proof: **s VERIFIED**, run by the main agent; log in cert/drat-trim-check.txt. The proof is not stored here (3.4 GB); its sha256 is in cert/SHA256SUMS, and xdepth.py plus CaDiCaL 1.9.5 regenerate it.
- Opus 5.5 review: the encoding is sound. Root fixed to OR is valid for every n. Its independent encoder, with the root fixed to AND, also gives UNSAT at depth 5 (944 s).
- Result: D(XOR_5) = 6 for De Morgan formulas (fan-in-2 AND/OR over literals). Computed here; not found in the literature, so it may be folklore.

## Remark (2026-12-23): parity depths forced without computation

Fable (AI model), by hand; the arithmetic and facts (2), (3) rechecked by the coordinator (Claude Opus 5.5).
Model as in sp419: formulas over fan-in-2 AND and OR with leaves x_i, NOT x_i, 0, 1; D(f) = least depth.
Three facts.
 (1) [cited] Khrapchenko 1971: every such formula for XOR_n has at least n^2 leaves. A formula of depth D has at most 2^D
     leaves. So D(XOR_n) >= ceil(log2(n^2)) = ceil(2 log2 n).
 (2) [by hand] D(XOR_ab) <= D(XOR_a) + D(XOR_b): in a least-depth formula for XOR_a on y_1..y_a replace each leaf y_j by a
     least-depth formula for the parity of the j-th block of b variables, and each leaf NOT y_j by the same formula
     with one variable of the block complemented at its leaves (which computes the complement at the same depth).
 (3) [by hand] D(XOR_n) <= D(XOR_m) for n <= m: set m - n variables to 0; their leaves become constants, which are leaves.
With D(XOR_2) = 2 ((x AND NOT y) OR (NOT x AND y); lower bound from (1)): D(XOR_4) = 4, D(XOR_8) = 6, D(XOR_16) = 8 by (1), (2).
 n:      2  3  4  5  6  7  8  9   10  11  12  13  14  15  16
 lower:  2  4  4  5  6  6  6  7   7   7   8   8   8   8   8      (1)
 upper:  2  4  4  6  6  6  6  8   8   8   8   8   8   8   8      (2), (3)
So D(XOR_n) is forced for n = 2, 3, 4, 6, 7, 8 and 12..16. The cases a computation can add are n = 5, where sp419 shows
6 (the lower bound 5 from (1) is not attained), and n = 9, 10, 11, where the value is 7 or 8 and is NOT determined
here; those instances (512 rows and more at depth 7) are beyond what our encoder handles.
Literature [per a literature gate run on 2026-12-23 by an AI executor]: no table of these depths was found (Knuth's
exercise covers n <= 4; no OEIS sequence); the known exact formula SIZE of XOR_5 (28 leaves, Rychkov) does not
decide its depth, since 28 <= 32.

Russian-language literature (sweep 2026-12-23): no depth result found. Formula SIZES: XOR_5 = 28 (Rychkov 1994), XOR_6 = 40 (Cherukhin 2008; Rychkov 2014 without computer); Rychkov's lower bounds n²+2 and n²+3 give D(XOR_6), D(XOR_7) ≥ 6 independently of Khrapchenko's argument above. Rychkov (2015–2025) describes all minimal parity formulas at n = 5, which might give a human proof for 28-leaf formulas, though not for 29–32 leaves.
