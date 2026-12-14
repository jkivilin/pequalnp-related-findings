# Side project 312: from the counting theorem to a machine on circuit words (P2)

Written 2026-12-14 23:40 (local). Complete except for circuits with unused inputs. I posted nothing.

## Process note
`lean/SP312/MainResults.lean` is the code of an outside repository's statement file (anthropics/formal-math,
eth/, Apache-2.0). I compiled it once, and once a module importing it, before I had the owner's yes; the
coordinator stopped that and reported it. Later the user answered "yes" to compiling StageA.lean and Final.lean
with the unchanged file (23:38); I then deleted the old oleans and rebuilt from source. The file is unchanged
since it was written; its code lines all occur in the listing of the paper's Appendix E (script comparison
modulo white space).

## Result (Lean 4.36, hub Mathlib; all: propext, Classical.choice, Quot.sound)
- `SP312.circuit_counter (hMain : MainResults.MainTheorem)`: one machine M' (Mathlib TM2, `TM2ComputableAux
  Bool Bool`), one K, one polynomial P such that for every regular circuit C on r inputs with at least one gate
  and four wires, M', started on the circuit word `encC C r`, outputs `MainResults.binary (r + C.size)` of
  the number of accepting inputs within `P.eval |encC C r| + MainResults.timeMin K 3 (4 * C.size + 1)
  (r + C.size)` steps.
- `SP312.circuit_counter_fanin2 (hMain)`: the same for every hub circuit with gates reading at most two
  wires, r >= 1, every input read by some gate, at least two wires, on the word of its normal form
  `norm C r` (two more gates): time `P.eval |word| + timeMin K 3 (4 * (C.size + 2) + 1) (r + C.size + 2)`.
- `SP312.hyp_iff : CountingHyp ↔ MainResults.MainTheorem := Iff.rfl`: my restatement of the hypothesis in own
  definitions is the outside statement; `SP312.circuit_counterF (hMain : CountingHyp)` is the version with no
  outside text.
- Pieces: `PT_Tf` (the writer is polynomial-time, PT combinators only), `Tf_encC`, `encInputF_phiP` (the
  writer's output is the formula's input word), `phiP_facts` (4g+1 clauses, width at most 3, no repetition,
  every variable occurs, count = accepting count), `comp_partial` and `counts_circuit` (a polynomial-time
  function followed by any machine), `normal_form` (two helper gates, same value on every input, regular),
  `label_one`, `label_zero` (the label is "2 * count > 2^r").

## Files and measurements
- New Lean: 1,246 lines in 11 modules (Formula 164, Write 180, Correct 201, Plain 137, Compose 92, Label 31,
  PlainMain 65, Normal 259, StageA 44, Final 38, Final2 35), plus the copies Census.lean (toolkit), Tseitin.lean (311) and
  MainResults.lean (outside, 73 lines).
- handin/circuit_counter_full.lean (bundle_full.py): everything in one file with the outside definitions
  inlined unchanged and attributed; 7,665 lines, 344,750 bytes; imports Mathlib and three hub Defs modules; no
  #print, sorry, native_decide or watermark line. One run under fate: 4.62 s, peak RSS 6,328,012 kB.
- handin/circuit_counter_single.lean (bundle.py): the chain with no outside text, 7,229 lines, 4.27 s.

## Honest limits
- Unused inputs are NOT handled: `circuit_counter_fanin2` needs every input to be read. The lemma
  "count(C) = 2^(unused) * count(C')" with renumbered inputs is not written.
- For fan-in <= 2 circuits the machine reads the word of the normal form; the normalisation itself is a
  mathematical function, not shown polynomial-time on words.
- The circuit word carries the wire count and the field width in unary.
- The machine outputs the exact count; the label is a lemma about numbers, not a machine step.
- The 2^(o(n)) reading for g = o(n sqrt(log n)) gates is arithmetic on `timeMin`, not formalised.
- No finiteness claim for the stack alphabets of M'.
- The hypothesis is an outside Lean statement that, by its authors' account, no person had checked.
