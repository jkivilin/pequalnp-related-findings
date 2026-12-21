# SP393 done

2026-12-21 15:42:09 UTC, Fable (AI model); reviewed, fixes applied 2026-12-21 15:45:47 UTC. lean/GapMCSPCore.lean (526 lines with watermark, sha256
b75a6fb97ffece8a..., lean/SHA256SUMS; 513 lines and eb6ff1907d47070a... before the watermark): 20 theorems, exit 0, no sorry, standard axioms only. Covers the word
identity and its sweep form (PROOF.md Step 4), the chain lemma of Barrington-Straubing with
the bound n > r^C and the chain as a sequence (Step 3), the homomorphism property for
segment values on a monochromatic chain (Step 3, abstract), the bridge from the chain lemma to the segment hypothesis, and the counting step as a
union bound against a concrete circuit evaluator, counting circuits with at most G gates
(factor G + 1 instead of a padding lemma) (Step 5). Not formalized: programs, the
Cai-Lipton lemma, truth tables and circuit complexity, the parameter inequalities, and the
assembly; so the theorem of 392 itself is not machine-checked. See NOTES.md for the map.
