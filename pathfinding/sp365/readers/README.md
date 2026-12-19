# Second readers of 365 (2026-12-19, both Opus xhigh, read-only, independent of each other and of Fable's review)

The `*.tail.lean` files are the readers' additions to `../lean/TseitinGb.lean`. To compile one, append it to the unwatermarked Final.lean (sha256 e9976957...; the watermark adds private marker theorems but changes no statement) and run `lake env lean` from pequalnp-proofs/lean.

## Reader 1: statement auditor (7 min)
It unfolded `tseitin_Gb_lower`, `_size` and `_unsat` from the Lean file alone, before reading the paper (`auditor_unfolding.md`).
- Every constant in the statement comes from the verbatim 364 prefix.
- After line 14,367 there are only measure instances, simp lemmas, linter options and `maxRecDepth`.
- Axioms are standard.
- The statement quantifies over every charge, every `Fr`, every refutation and every d >= 1 with depth <= d.
- It implies Xiao's (1.1) for b >= 1e160.
- It is more general than the paper in the charge.
- The width, variable and clause counts of Thm 1.1 are not stated.
- `nonempty_b1`: the degenerate b = 1 instance has a one-line refutation (`auditor_checks.tail.lean`).

## Reader 2: adversary (20 min). Verdict: not broken (formally)
- It recompiled the file (exit 0, 251 standard prints). The 364 prefix is cmp-identical.
- A dependency walk found about 30 project constants, none of them from SP365.
- A restatement with no namespaces typechecks against `SP365.tseitin_Gb_lower`.
- `Rev.refG2` (`adversary_G2_refutation.tail.lean` and its log) is a 13-line, depth-1, size-38 resolution refutation of the Tseitin mod 2 formula on G_2, with charge 1 at (0,0), in the type `SP363.Refutation 3 ... Empty`. It uses standard axioms. It shows the Refutation type is inhabited for a small instance; the theorem itself needs b >= 1e160.
- Strength of the system, the reader's own assessment, not checked against the literature here: Shoenfield-style rules; the MOD axioms match the standard MOD_p axioms of the AC0[p]-Frege literature (Buss-Impagliazzo-Krajicek-Pudlak-Razborov-Sgall); DAG-like proofs; depth counts OR and MOD gates.
- The numeric conditions were evaluated independently at b = 1e160 and larger (budget about 0.0102).
- Thresholds where the bound beats S >= b^2: depth 2 at 1e241 / 1e250.
- Residual risk: the trust base (kernel, Mathlib oleans). Leanchecker and nanoda were run afterwards (`../kernel/`).
