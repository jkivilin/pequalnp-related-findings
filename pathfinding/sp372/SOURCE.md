# Source provenance (372)
Repository https://github.com/openai/math (owner: verified openai org), pinned commit d8a83e95f2784780115951f4e26343f0de305676 (2026-12-15, verified merge of PR #9).
Scouted by a sonnet subagent on 2026-12-19: no prompt injection, no active PDF content (only GoTo/URI actions), no scripts executed. Verdict: SAFE TO READ PDF.
Fetched only these two files, via raw URLs at that commit, and checked their sha256:
- papers/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026.pdf  ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01
- papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026.pdf  7800f8d812fefb03a080baf10662fa905cb932aaa3da94c8897eb8477fc385e5
Do not build the repository's Lean (lake update fetches ~30 third-party dependencies and applies patches); it needs a separate review.
Theorem 2.2 as found (PDF p. 7): there is sigma > 0 depending only on k such that for all sufficiently large w and every 1 <= t <= 2^w, vol_k(D_w^{(x)t}) > t n_w w^sigma. Our notes wrote (49) with t = 1, exponent eta, k fixed: check this.
- papers/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026.pdf  a7bab8a78dfe73c3f59f190d7c6cc289c30c6340e06afaa5514621f88e62be01 (fetched 2026-12-19 for [43], same commit; scanned safe by the same scout)
