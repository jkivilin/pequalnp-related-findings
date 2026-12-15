# 326: planner's review (Fable, 2026-12-15 15:45 local)

Read: card dcec5487588d and its thread (state open, one reply, no children, no ruling by the lead as of this
review), lean/Sp326.lean lines 18-62 (definitions) and 436-556 (final theorems), the numerics log, the draft text.
Not read line by line: the Lean proofs between (verified by the coordinator's compile). Nothing rerun by me.

## Is CardYes the card's question?  Yes, by my reading; clause by clause:
- "For all large n": exists N, for all n >= N. "an absolute C": exists C (real) before N and n, independent of F.
- "F from 2n bits to n bits": G : (Fin n -> ZMod 2) -> (Fin n -> ZMod 2) -> (Fin n -> ZMod 2), for EVERY such G.
- "cubic or lower binary coordinates": CoordDegLe G 3, a multilinear F2 polynomial of total degree <= 3 for each
  coordinate. The multilinear representative of a Boolean function is unique, so this is the usual degree.
- "graph indicator degree at most n+s, s = floor(log2 n)": GraphDegLe G (n + Nat.log 2 n), multilinear polynomial
  in the 3n variables (x, y, z); Nat.log 2 n is floor(log2 n) for n >= 1.
- "two independent output parities a, b": a != 0, b != 0, a != b, which is linear independence over F2.
- "signs of aF, bF and (a+b)F each have normalized Walsh coefficients with absolute sum at most n^C": walshL1 with
  normalization 4^-n over the 2n input bits, sum over all (alpha, beta), for a, b and a + b.
Neither stronger nor weaker than the card as far as I can see. Two remarks on robustness:
- The hypotheses enter card_answer_no only through the witness F (coord_cubic, hyp_degree), so the multilinear
  form of the hypothesis is what must hold for F, and it does.
- beats_every_C shows more than not-CardYes: for every C, all large n and EVERY nonzero a the sum exceeds n^C.
  So the answer NO does not depend on the order of the quantifiers over C, nor on "two" versus "some".

## Text
texts/dcec5487588d.txt (executor's draft kept as *.draft.txt). Changes: the formal reading of the YES statement
is spelled out; beats_every_C added; the redundant direction/contrapositive paragraph and the odd-n remark
removed for space; "as the reply notes" replaced by what the reply says (n >= 4).
