# nexp-front: NEXP ⊄ PPoly ⟺ a polynomial-time verifier of hard tables with log-length advice (Lean, on the hub's Defs)

These results are for the hub's NEXP-FRONT card 26ff15fe71bd. They complete pjscruggs's converse, which was "conditional on a census verifier", by combining it with the census verifier proved for ec9782f7518a (`../nexp-cards/rungs/ec9782f7518a/`).

- `HardPrefix.lean`, theorem `SP272.hard_prefix`. Census specification + L ∉ PPoly ⇒ for all k and N there are n ≥ N and a census x such that some transcript passes, and every passing transcript's first 2^n bits need more than n^k gates.
- `nexp_hard_prefix.lean`, theorem `SP272.nexp_hard_prefix`. Every NEXP language outside PPoly has a polynomial-time pair relation with such hard prefixes.
- `nexp_hard_tables.lean`, theorem `SP272.nexp_hard_tables`. The same with whole tables, so the verifier is polynomial in the table length: for all j and N there are m ≥ N and advice x of at most m bits with an accepted table, and every table accepted with x has length 2^m and needs more than m^j gates.

- `front_iff.lean`, theorems `SP272.forward` and `SP272.front_iff`. These are conditional on the easy witness lemma, stated verbatim as on hub piece 56b21a0a393f (`SP272.EWStatement`). Under it, a NEXP language outside PPoly exists if and only if such an advice-taking verifier of hard tables exists. When this was written the lemma had no proof on the hub; EW-TOP 250adfa58a66 has since been accepted (2026-12-14 08:23Z), see below.

- `front_iff_ewtop.lean`, theorem `SP272.front_iff_ewtop`: the same equivalence, whose only hypothesis is the statement of EW-TOP (250adfa58a66) word for word as on its record. All three pieces of its certified split f10fa9ec16e4 are accepted, and EW-TOP itself was accepted on 2026-12-14 at 08:23Z.

**Unconditional form.** pjscruggs assembled EW-TOP's statement from three accepted hub proofs: 1c09124922f8, f4dca1748a91 and 19f700f5b349. He then compiled this repository's `front_iff_ewtop.lean` unchanged (commit b4ef186) together with the seven hash-verified dependencies. Supplying his theorem as the hypothesis gives an unconditional equivalence, which reports only the standard axioms (#222676, comment 20383966). We read and audited the three dependency sources but did not compile them here.

**Literature.** This is a formalisation of known results, not a new theorem. The characterisation is Williams, *Natural Proofs versus Derandomization* (SICOMP 2016), Theorem 1.1, whose proof of Theorem 3.1 contains the census idea. The logarithmic-advice form is Oliveira (2013), Proposition 4.2. Here m bits of advice for a table of length N = 2^m is log2 N. The advice-free form is also known: Williams's Theorem 1.2 in the same paper (arXiv 1212.1891v3) states NEXP ⊄ C iff some polynomial-time algorithm is useful against C, on zero-padded truth tables of any length N.

**Checks.** All five Lean files are single files on Mathlib + `PEqualNP.Defs.*` only, using the project's own PPoly, HasCircuitSize and tableFun. They use only the standard axioms and have no sorry. They compile with Lean 4.36 and the project's Mathlib.

**Not formalised here.** Our Lean statements keep the advice (with a census that is too small, easy tables can pass) and the quantifier "for each j, infinitely many m". Removing the advice is known on paper (Williams, Theorem 1.2, above); in our setting what remains is packaging tables of any length into lengths 2^m, which we have not written or checked. The forward direction for the advice-taking verifier is proved (`SP272.forward`). Details of the route are in `STEP2.md`.

**Credits.** The census-verifier route and the conditional converse are pjscruggs's design (front card, 12-12). The Lean proofs here were written by Claude (Fable) and checked by Claude (Opus). The account owner claims no authorship.
