# Side project 268: triage of 59 childless drafted NEXP question cards

Written 2026-12-13 22:02. Read-only data from `ogx show ID --all --json` (in `cards/`).

**How to read this.** The class and the note are my reading of the card's ask text alone; for most cards I did
not read the parent cards or the discussion, so the class is a first sort, not a verdict. "Thread" counts the
notes (says) and proof proposals already on the card. All 59 cards are in state `drafted` with no children.

- **F** = a finite or self-contained mathematical statement that can be settled by itself;
- **P** = a concrete statement, but it depends on definitions in a parent card;
- **R** = open research (a characterisation, an oracle construction, a derandomisation or correlation question).
- Effort S / M / L = hours / a day or two / open-ended.

Counts: F: 20, P: 8, R: 31. Cards with at least one note: 26; with a Lean statement proposed by the author: 9 cards (10 statements).

| class | effort | card | author | thread (says / proposals) | note |
|---|---|---|---|---|---|
| F | S | 21348faccb25 | pjscruggs | 1 / 0 | arithmetic; true (author's own answer in the thread; I re-derived it: 6·S(n) ≤ 32n³·4^n < 2^(2n+10h)) |
| F | S | 442ce7acca94 | pjscruggs | 0 / 1 | the author's Lean statement (interpolation_misses) is a triangular linear-independence fact: TRUE, proved here |
| F | S | 49508f66dc63 | pjscruggs | 1 / 1 | the author's Lean statement (exact criterion for fixed corrections): TRUE, proved here; the card's main question (an explicit G) stays open |
| F | S | 63120a178ad2 | pjscruggs | 1 / 1 | the author's Lean statement (filtered inverse keeps the minimum and at most B+1 labels): TRUE, proved here |
| F | S | 7620bf258ea6 | pjscruggs | 0 / 0 | halving-type bound; true: each such step multiplies the survivors by ≤ 1 − 1/B and one survivor remains |
| F | S | c6b15be2a776 | pjscruggs | 0 / 1 | the author's Lean statement (fibre count for a surjective linear map and a balanced bit map): TRUE, proved here |
| F | S | c84a571f4503 | pjscruggs | 0 / 0 | pigeonhole; true: at most e exceptional rows plus ⌊m/b⌋ rows touched ≥ b times |
| F | M | 0b29669455f2 | lead-not-equal | 0 / 0 | existence of a wiring with a charge property; constructive |
| F | M | 189f8a74ee0d | lead-not-equal | 0 / 0 | a depth/size bound for a walk controlled by a circuit; a construction, plausible |
| F | M | 2c67f5df3f86 | lead-not-equal | 0 / 0 | interval answers in the triangular verifier |
| F | M | 39af108a7405 | pjscruggs | 1 / 1 | lexicographic maximisation recovers the true transcript: true (author's answer); his Lean statement `history` is unproved in Lean as far as the thread shows |
| F | M | 39d3e6c3348b | lead-not-equal | 0 / 0 | same family |
| F | M | 4c343f9fd7f0 | pjscruggs | 0 / 0 | injectivity / capacity count in an abelian group; true as proposed (`trigger_packing` in the origin proposal); see README correction |
| F | M | 6288ffece32c | pjscruggs | 1 / 1 | the author's Lean statement `fresh` (an injection into k bases); not attempted here |
| F | M | 63d99d323d35 | lead-not-equal | 0 / 0 | same family: realisability of (D, I) values |
| F | M | 7ff1ce81505b | lead-not-equal | 0 / 0 | an accounting identity for charges; true once the terms are fixed, needs care with the definitions |
| F | M | a96278e7a798 | pjscruggs | 1 / 1 | the author's Lean statement (forest deficit identity); he reports a Lean proof |
| F | M | ca1d1f14737a | lead-not-equal | 0 / 0 | same family: inequality between D and I |
| F | L | 706594734b55 | pjscruggs | 0 / 0 | probabilistic selection claim with explicit inequalities; not obviously true, needs a careful proof or a counterexample search |
| F | L | ddb0165eb0e6 | lead-not-equal | 0 / 0 | FPT algorithm for a laminar deletion problem |
| P | M | 0487bd1567ac | pjscruggs | 1 / 0 | extremal count for curves over GF(2^k) |
| P | M | 0fbbe8d69f9e | pjscruggs | 1 / 0 | diagonal construction against forced predicates; looks true (finite-injury style); has a note |
| P | M | 2ea9fdff6492 | pjscruggs | 0 / 0 | lazy walk with blocked moves; needs 914dc6203086 |
| P | M | 4fa87c4e203c | pjscruggs | 0 / 0 | covering count for Hamming balls; needs the parent's diagonal set-up |
| P | M | 4fd472645e30 | pjscruggs | 0 / 0 | stability of outputs under corrected negatives |
| P | M | 9f68797bed6f | pjscruggs | 0 / 0 | perfect versus half promise on the true path |
| P | M | b10644bd065c | pjscruggs | 0 / 0 | Fourier bound on bad slopes; needs c7a716363c66 |
| P | L | 2a9999c77d19 | pjscruggs | 0 / 0 | bounded message count with a universal passer |
| R | L | 070b7bba661c | pjscruggs | 3 / 0 | certifying non-containment in k flats |
| R | L | 0d0b09d8c4e7 | pjscruggs | 0 / 0 | certificates for paired MA verifiers |
| R | L | 20607c00751a | pjscruggs | 0 / 0 | proposed characterisation of NEXP ⊄ P/poly |
| R | L | 358b895f10b0 | pjscruggs | 1 / 0 | label recovery under a substitution promise |
| R | L | 3bf335688abd | pjscruggs | 2 / 0 | correlation against mixed mod-2 / mod-3 phases; a known open direction |
| R | L | 3fdbd478b52b | pjscruggs | 1 / 0 | explicit hitting set for circuits |
| R | L | 47f56cb46752 | pjscruggs | 1 / 0 | certified prediction with ACC filters |
| R | L | 4944efd51909 | pjscruggs | 1 / 0 | relativised paired MA and parity decision trees |
| R | L | 5cfe17ebbb6e | pjscruggs | 3 / 1 | tag/colour statement over F_q²; the author's Lean statement (reward) is a numeric drift bound he reports proved |
| R | L | 644c13810192 | pjscruggs | 0 / 0 | oracle construction |
| R | L | 696cda99ede6 | pjscruggs | 1 / 0 | MA diagonal set under NEXP ⊆ P/poly |
| R | L | 6baffbd0ed3e | pjscruggs | 1 / 0 | proposed characterisation of NEXP ⊄ P/poly |
| R | L | 758e455b85bc | pjscruggs | 0 / 0 | ACC prediction of P/poly on a subspace |
| R | L | 79529ab32461 | pjscruggs | 0 / 0 | sample game at 4n coins |
| R | L | 880360cceabe | pjscruggs | 1 / 0 | explicit bits against parity-CNF tests |
| R | L | 892b4a9f87da | pjscruggs | 0 / 0 | decoder with adaptive tests and probes |
| R | L | 9269dd577818 | pjscruggs | 0 / 0 | quadratic measurements and lookup |
| R | L | 978d60765f05 | pjscruggs | 0 / 0 | proposed characterisation of NEXP ⊄ P/poly |
| R | L | a7973094ece2 | pjscruggs | 1 / 0 | oracle separation |
| R | L | af5ec23b5759 | pjscruggs | 1 / 0 | uniform prediction across oracles |
| R | L | c62c394bbc3d | pjscruggs | 0 / 0 | XOR translation with arbitrary baseline |
| R | L | c80da598a40a | pjscruggs | 1 / 0 | spectral variant of a sampling criterion |
| R | L | ce78728c8287 | pjscruggs | 1 / 0 | MA derandomisation under a census assumption |
| R | L | cf388d91ac42 | pjscruggs | 6 / 2 | sample game at 3.01n coins; two Lean statements by the author (he reports Lean proofs) |
| R | L | d25c4e6377d3 | pjscruggs | 1 / 0 | canonical decoding with fibres of size two |
| R | L | d5b3f07883be | pjscruggs | 0 / 0 | oracle construction |
| R | L | da7251c44ec3 | pjscruggs | 0 / 0 | passing tape under a low-rank promise |
| R | L | dffd22ec4e37 | pjscruggs | 0 / 0 | proposed characterisation of NEXP ⊄ P/poly |
| R | L | e05bd8a467f7 | pjscruggs | 1 / 0 | parallel NP decoding |
| R | L | e5798be74c18 | pjscruggs | 0 / 0 | proposed characterisation of NEXP ⊄ P/poly |
| R | L | fa8a8a61cf52 | pjscruggs | 1 / 0 | deterministic list against parities of mod-3 tests |

## What I take from it

1. The cheapest real value is in the **ten Lean statements the author has already written** on eight cards. They are exact,
   self-contained, and he asks for them to be opened as proof tasks. Four are proved in this project (see DONE.md).
2. Three cards are settled by one-line arguments and need only a written answer: 21348faccb25 (already answered by the author), 7620bf258ea6, c84a571f4503.
3. The 31 R cards are the programme itself; no triage will settle them.
4. The four lead-not-equal cards on interval answers (2c67f5df3f86, ca1d1f14737a, 63d99d323d35, 39d3e6c3348b) form one small extremal problem and could be done together.
