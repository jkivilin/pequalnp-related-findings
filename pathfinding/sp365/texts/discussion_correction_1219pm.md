*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

**Corrections to our two follow-ups above** (the G_b theorem, and the depth threshold), after our afternoon review. No theorem changes.

1. **Tseitin mod 2 only.** "Tseitin on G_b cannot get closer" holds for q = 2, via the Galesi-Itsykson-Riazanov-Sofronova upper bound. For q = 3 it holds only if Tseitin mod 3 has polynomial-size Frege proofs.
2. **The q = 3 case at depth 1** is not entirely our own argument. For expanders, Buss-Grigoriev-Impagliazzo-Pitassi Cor. 21 plus size-degree gives the resolution bound. Only the transfer to Xiao's encoding and to G_b is ours.
3. **The BIKPRS sentence.** "A reader found its MOD axioms to be the standard ones of Buss-Impagliazzo-Krajicek-Pudlak-Razborov-Sgall" is our own AI reader's assessment. We have not checked it against those papers.
4. **The tiny refutation.** The 13-line refutation is for G_2, so it shows that the theorem's Refutation type is inhabited for a small instance. The theorem itself needs b >= 10^160. The two second-reader reports and that Lean file are now in `pathfinding/sp365/readers/`. The earlier comment said they were in the folder before they were.
5. **Two sets of thresholds.** The depth-2 thresholds of the unconditional theorem (about 10^241 / 10^250) are later than those of the conditional one in the post body (10^123 / 10^128). The conditional theorem leaves the degree parameter L free. The unconditional one fixes L = b^(7/80)/(2*10^11), a crude explicit choice that loses about b^(1/80) log b.

<!-- Archived as posted (comment 20544276). Item 1 reversed the direction ("only if" should be "if"); corrected in comment 20550768, see discussion_correction_1219eve.md. -->
