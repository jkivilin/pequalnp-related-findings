# Side project 349: done (2026-12-18 00:27)
Independent check of Xiao, arXiv 2612.22450 v1. Planned and executed by Fable. Posted by the coordinator on hub card 1e446bfdea06 (56747b32); the random-matrix inputs were checked afterwards (VERDICT.md section 8), so the posted text is more cautious than the verdict.
- VERDICT.md: no gap found. Sections 2-4 and Appendix A verified by hand line by line; Section 5 verified
  conditional on two cited random-matrix facts; Appendix B and the Lean development not checked.
- scripts/rank_half.py [computed, exact arithmetic mod p]: the inner claim of Lemma 3.4 holds in 1,450 random
  instances. scripts/gue_check.py [computed, floating point]: the spectral event holds in 97 to 100 percent of
  samples at b = 100, 400, 1000; the deletion ratio of Lemma 5.1 is at most 4.3 (claimed 12).
- texts/xiao_check.txt: post-ready text.
- Literature: arXiv v1 only; one web search, no comments or errata found.
For the coordinator to double-check: the verdict rests on one reader; the random-matrix citations were not
opened; the equivalence of the Section 2.2 system with standard AC0[p]-Frege was taken from Pang's definition.
