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
