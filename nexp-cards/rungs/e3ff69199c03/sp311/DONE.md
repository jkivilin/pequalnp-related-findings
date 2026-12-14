# Side project 311: scoping study on formalising the preprint behind the classifier's superlinear reach

Written 2026-12-14 23:14 (local). Reading only; details and quotes in REPORT.md. I posted nothing.

Answer in short:
- The classifier uses two statements of the OpenAI preprint: the #k-SAT main theorem (direct route, g =
  o(n sqrt(log n)) gates) and the Boolean tensor contraction theorem (excess route, e = o(n sqrt(log n))).
  Both routes give sqrt(log n), not log n.
- The main theorem already has Lean formalisations by the two labs: OpenAI's own for a weaker exponent, and
  Anthropic's independent development (1,050 modules) whose Mathlib-only statement, in steps of Mathlib's
  multi-stack machine and with the bound km/sqrt(log m), is exactly what the direct route needs. Mazor-Pass
  (ECCC TR26-347) exists and is a human proof of 2^(eps N) for #3SAT, without the rate.
- The tensor theorem has no formalisation that I found.
- Recommendation: do not formalise the preprint; formalise our own missing piece, the count identity between
  a gate list and its gate-by-gate 3-CNF (300 to 600 lines, combinatorial), and optionally the machine-level
  bridge (1,500 to 3,000 lines). The excess route stays conditional.

## Added 23:20: P1 done, audit done
- P1: lean/Tseitin.lean (452 lines), `SP311.tseitin_count`: for a hub circuit whose gates read at most two
  wires, on r inputs, a CNF on r + C.size variables with no repeated clause, at most 4 C.size + 1 + (r + C.size)
  clauses, each of at most 3 literals, every variable occurring, whose satisfying assignments are as many as
  the accepting inputs. Standard axioms. handin/tseitin_count.lean (452 lines, 19,108 bytes, imports Mathlib
  and PEqualNP.Defs.CircuitLowerBounds, theorem X = stmt_tseitin.txt, 529 bytes): 1.59 s, peak RSS
  6,006,812 kB, one run under fate.
- Audit: AUDIT.md. No mismatch with the Anthropic statement for the direct route, with one gap on our side:
  the per-variable tautology clauses make the clause count depend on r, so unused inputs must be removed
  first (not in Lean).

## Added 23:23: 311b done
- `SP311.tseitin_fin` (same file, now 653 lines): for a hub circuit with fan-in at most two on r inputs there
  are n' <= r + C.size and a clause list over `Fin n' × Bool` with no repeated clause, at most 4 C.size + 1
  clauses whatever r is, each of at most 3 literals, every variable occurring, and
  (number of accepting inputs) = 2^(r + C.size - n') * (number of satisfying assignments). The last factor is
  written exactly like `numSat` of the Anthropic statement file. Standard axioms.
  Method: no change to the circuit; the variables that occur in the formula without tautologies are renamed
  to `Fin n'` (`SP311.rename_count`), and the other variables are free, which gives the power of two.
- handin/tseitin_fin.lean: 652 lines, 29,543 bytes, imports Mathlib and PEqualNP.Defs.CircuitLowerBounds,
  no #print; theorem X = stmt_tseitin_fin.txt (507 bytes). One run under fate: 1.69 s, peak RSS 6,014,908 kB.
- This closes point 1 of AUDIT.md (the clause count no longer depends on r). Still not in Lean: the two
  thresholds 4 <= n' and 2 <= number of clauses (they hold for circuits with enough used wires and gates but
  are not derived), and the machine that writes the input word (P2).
