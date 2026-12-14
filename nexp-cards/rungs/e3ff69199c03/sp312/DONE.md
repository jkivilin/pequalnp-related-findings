# Side project 312: from the counting theorem to a machine on circuit words (P2)

Written 2026-12-14 23:34 (local). INTERIM: everything except the final link to the outside statement file is
compiled. I posted nothing.

## Process note (to be read first)
`lean/SP312/MainResults.lean` is the code of an outside repository's statement file. I compiled it once, and
once a module importing it (the first version of StageA.lean), before the coordinator reminded me that outside
code is compiled only after the owner's yes. Since then nothing importing it has been compiled and the file is
unchanged. The two modules that import it, StageA.lean (44 lines) and Final.lean (34 lines), are written but
NOT compiled in their present form.

## What is compiled (Lean 4.36, hub Mathlib; axioms propext, Classical.choice, Quot.sound; no outside import)
- Formula.lean (164 lines): `Reg C r` (every gate reads exactly two earlier wires, every input is read, the
  output wire exists); the formula `psi C r` (four clauses of three literals per gate, one output clause);
  `psi_facts`, `sat_psi`.
- Write.lean (180): the circuit word format and the writer `Tf`; `PT_Tf`: `Tf` is polynomial-time (by the PT
  combinators of the census toolkit; no machine built by hand).
- Correct.lean (201): `encC C r` (the circuit word: N in unary, the field width in unary, r and the output
  index in binary, per gate a 4-bit truth table and two wire indices); `Tf_encC`: on regular circuits `Tf`
  writes `1110`, `1^N 0` and the clause fields of `psi C r`.
- Plain.lean (137): the formula with literals in `Fin (r + C.size) × Bool` (`phiP`), `phiP_facts` (4g + 1
  clauses, width at most 3, no repetition, every variable occurs, count = number of accepting inputs), my own
  definitions of the input and output words (`encInputF`, `binaryF`), and `encInputF_phiP`:
  `Tf (encC C r) = encInputF 3 (phiP C r h)`.
- Compose.lean (92): `comp_partial` (a polynomial-time function followed by ANY machine, from the toolkit's
  `comp_run`) and `SP312.counts_circuit`: if a machine M, started on `encInputF 3 (phiP C r h)`, outputs the
  count within `t C r` steps for every regular circuit with at least one gate and four wires, then one machine
  M' and one polynomial P exist with: M', started on `encC C r`, outputs the number of accepting inputs of C
  within `P(|encC C r|) + t C r` steps.
- Label.lean (31): with c accepting inputs of 2^r: rejecting at most a 2^-n fraction (n >= 2) gives 2c > 2^r;
  accepting at most a 2^-n fraction gives 2c <= 2^r. So the label is "2 * count > 2^r".
Also in the folder: Census.lean (toolkit, unchanged copy) and Tseitin.lean (copy of 311).

## What waits for clearance (written, not compiled)
- StageA.lean: `phi := phiP` in the outside file's type; `phi_facts` and `stageA` (the outside MainTheorem
  gives a machine counting on `MainResults.encInput 3 (phi C r h)` within
  `MainResults.timeMin K 3 (4 g + 1) (r + g)`). An earlier, longer version of this module did compile.
- Final.lean: `SP312.circuit_counter (hMain : MainResults.MainTheorem)`: one machine M', K and a polynomial P
  such that M', started on `encC C r`, outputs the accepting count within
  `P(|encC C r|) + timeMin K 3 (4 * C.size + 1) (r + C.size)` steps.
These two need the outside definitions to unfold to my plain ones (`encInput` = `encInputF`, `binary` =
`binaryF`, `numSat` = the filter count, `IsKCNF`, `AllOccur`); they are written to do so, but that is exactly
what the compile would check.

## Honest limits
- Regular circuits only: gates of fan-in exactly two reading existing wires, every input read. No unused
  inputs, no constant or unary gates. (311b handles the general case for counts, not for the machine.)
- The circuit word carries the field width in unary and the wire count in unary; they are functions of the
  circuit, but a reader may call the format generous.
- "Labels": the machine outputs the exact count; the comparison with 2^r is a lemma about numbers, not a
  further machine step.
- The 2^(o(n)) reading for g = o(n sqrt(log n)) gates is arithmetic on `timeMin` and is not formalised.
- No claim that M' has finite stack alphabets.
