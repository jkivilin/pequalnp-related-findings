# Reviews of 360

Five independent read-only reviews (Claude Opus 5.5, xhigh effort) of the Lean files written by Claude Fable 5.2. Each compiled its own copies, plainly and with autoImplicit false, and checked axioms and forbidden constructs.

1. DecoderQ2.lean (q = 2): definitions match 352 Sections 0-1 and 351 Section 10; LGood is Xiao's (4.2) at q = 2; eqDecoder_equivariant is (4.1) modulo constants. Non-vacuous: K_n with all + signs, n >= 1000 L. Requested: theoremA_ends, theoremA_cond (added).
2. DecoderQ.lean core and graph wrapper: QLab (antisymmetric on ordered pairs) is a faithful form of (Z/q)^E with Xiao's orientation. Found: the union-bound event quantified over every maximiser could not be union-bounded; fixed with an explicit selection W and a support guard.
3. Decoder construction and first probability lemmas: the t = 0 / one-phase-per-class reading of 352 Section 2.1 confirmed. Advised: a measurable phase plus inclusion for the outer-measure statement; joint real and imaginary parts for the small ball.
4. prob_bound and theoremB_final: product law, measurable cover and Fubini step confirmed; code cover (1+2mq)^L confirmed. Found: the arc hypothesis holds only for offsets with a continuous law (uniform on the circle), not for offsets on the q-th roots.
5. Final (theoremB_uniform, small ball, arc): no correctness issue. Earlier statements unchanged by elaborated signature. Non-vacuous: K_n, n = 1e9, q = 3, L = 1, beta = 0.03, h0 = 1/2, right side about 0.318. Constants (see DONE.md): L at n = 1e48 is 121 (q = 3) and 83 (q = 5) against 260 and 158 by hand; the n^(1/6) slope and the threshold near 1e37 survive.

Archive check: all five files watermarked and recompiled, exit 0, standard axioms only (12 + 27 + 3 + 4 + 2 axiom prints), no sorry or native_decide; logs/*.watermarked.log; lean/SHA256SUMS.
