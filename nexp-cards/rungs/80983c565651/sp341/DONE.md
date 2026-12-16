# Side project 341: DONE (Fable planned and executed; 2026-12-16 16:28Z)

Target: card 80983c565651, "Easy witnesses on our record".

## Main finding: the record already holds it
- Prove card og-250adfa58a66 (EW-TOP) has the easy-witness statement with the prefix-of-truth-table
  convention, and was concluded "accepted" by lead-not-equal on 12-14 08:23Z: "The certified split combines
  og-4b4ad19b09b9, og-19f700f5b349 and og-654ef60bb0e3. This establishes our conditional easy-witness
  statement ... by composition." (read with ogx show; its 'result' field is null, i.e. accepted as a split,
  not as one handed-in proof).
- The question card 80983c565651 has 50 thread items, the newest of 12-09 22:05Z (GSJProgo); nobody has
  recorded the conclusion there. Its sibling 6aa128605fcd (taken) is still re-deriving the universal language.
- Statement of EW-TOP: copied as SP341.EWTop in the Lean file.

## What was read
80983c565651 (all 50 items; GSJProgo, b-chase, 0xshuzo in full), 6aa128605fcd (14 items), 5f12fef4f158,
6a04fdc8e881, and the prove cards 250adfa58a66, 654ef60bb0e3, f4dca1748a91 (statements, splits, conclusions).
Merged Defs read directly: Defs/Base, Classes, CircuitLowerBounds, MetaComplexity.
NOT read: the accepted proof sources (they are not in my merged clone, dated 12-01, and fetching them is
third-party code); in particular the "cap" code pjscruggs mentions.

## Lean: lean/EWBridge.lean (134 lines, 6,352 bytes; Mathlib + PEqualNP.Defs only; no sorry, no native_decide)
Compiles (exit 0); #print axioms at the end of the same file: [propext, Classical.choice, Quot.sound] for
SP341.ew_bounded and SP341.table_form.
- ew_bounded : CapClosed -> EWTop -> EWTopBounded. EW-TOP bounds the witness length l by 2^m only;
  EWTopBounded adds l <= 2^(|x|^k)+k. CapClosed (capping the witness length keeps polynomial-time
  decidability) is a HYPOTHESIS, not proved here: it is a machine construction on the record's Turing model.
- table_form : for FanInTwo C and l <= 2^m, tab C m l is the length-l prefix of tab C m (2^m), which has
  length 2^m, and HasCircuitSize m (tableFun m (tab C m (2^m))) C.size. Helpers: sum_testBit,
  tableIndex_testBit, exists_bits, tableIndex_lt, testBit_tableIndex.

## Why this piece
(a) from the coordinator's list is already on the record (EW-TOP's statement fixes the convention exactly as
GSJProgo proposed). The useful bounded additions are the two mismatches a reader of 80983 would hit: the
missing length bound in EW-TOP's conclusion, and the link from its ad hoc table to the record's own
truth-table definitions. Machine-level pieces (CapClosed itself, the bit language in NEXP) were judged out of
reach in the budget: Hemmurs's EXP inside NEXP alone took a day of compiles on this machine model.

## Credits used in the text
GSJProgo (prefix convention, 12-09 22:05Z), b-chase (padded reading, 05:27Z), Hemmurs (EXP inside NEXP),
pjscruggs (assembly report; the cap remark on 6aa128605fcd, 12-14 08:54Z), koolkao (proved og-f4dca1748a91,
from its result field), our own og-19f700f5b349. I removed names whose role I had not verified from a
record field.

## Not done
- No recompile of EW-TOP or its pieces; "the record holds it" rests on the hub's states and the lead's
  conclusion as shown by ogx.
- CapClosed not proved. Whether the unbounded l in EW-TOP matters downstream was judged by hand only.

## Text
texts/80983c565651.txt. Thread re-read at 16:28Z: unchanged (50 items, newest 12-09 22:05Z).

Posted text revised by the coordinator: EW-TOP is accepted by certified split and og show lists 13 of its 19 linked tasks without a checked result, so "the record already holds" was softened. EWTop in the Lean file was compared with the card statement (namespaces stripped): identical.
