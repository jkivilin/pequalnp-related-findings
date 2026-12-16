# PROGRESS 335 (UTC)

- 2026-12-16T08:23Z start; workdir created; read SP334 FourForm2pq.lean and check output.
- 08:24Z cards read (ogx show, read-only). 046772da76dd: anItalianGeek finding at 2026-12-16T07:25:51Z (YES, rank-bound proof, different from ours). 14a62f89edf3 (survey, board-3): no replies.
- 08:25Z cover hand check for 4pq (12 divisors 1,2,4,p,2p,4p,q,2q,4q,pq,2pq,4pq):
  C0 = 1|2|4|4p|4pq, C1 = p|2p|2pq, C2 = q|2q|4q, C3 = pq; each a divisibility chain; sizes 5+3+3+1 = 12, union = all 12. Width 4 (antichain {4, 2p, 2q, pq}).
- 08:25Z FourForm4pq.lean = FourForm2pq.lean with SP334 -> SP335 (namespace only).
- 08:26Z first compile (fate, 8G): clean apart from if_true/if_false deprecation warnings; axioms OK.
- 08:27Z (c) added: fourform_vanish_of_dvd_4pq, fourform_vanish_two_pow_mul (a <= 2), and the general
  width_pow_mul / fourform_vanish_of_dvd_pow_mul (n | r^a p q, r,p,q distinct primes, any a; classes by
  (p|d, q|d), then the r-exponent orders each class). Deprecations fixed.
- 08:27Z final compiles: FourForm4pq.lean 2.75 s (no output), FourForm4pq_check.lean 2.72 s; both rc 0;
  FourForm4pq_check.out: all 7 printed theorems [propext, Classical.choice, Quot.sound].
  Negative control (decide on 1 = 2) through the same fate pipeline fails with rc 1, so the pipeline is live.
- 08:29Z texts drafted: 046772da76dd.txt 1853 chars, 14a62f89edf3.txt 1995 chars (trimmed from 2054); ASCII, no paths.
- 08:30Z DONE.md written.
2026-12-16 08:30:28Z Planner review (Fable): 046772 text OK as is; 14a62 text corrected (index-bound question answered yes by hand; trimmed). Chain cover and antichain checked by hand; Lean statements read.
