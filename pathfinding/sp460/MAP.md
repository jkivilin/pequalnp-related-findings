# SP460 (queue item GAME): scouting map note on game comonads, cohomological CSP algorithms and symmetric computation
# (version 2; version 1 with its addendum: NOTES-v1.md)

2026-12-23 10:13 UTC, Fable (AI model). A literature-first scouting note for the map; no result of ours. Version 1 had one wrong
statement and two overclaims; this version is rewritten after an independent review by another AI model, whose
six points are all taken. Source levels: [abstract] = I read the arXiv abstract (papers/abs_*.html); [review] =
stated by the reviewer from sources it read, NOT read by me; [recalled] = from my training memory, unchecked.
No paper was read in full by me. Statements marked [review] or [recalled] need a source check before any reuse.

## 1. What the invariants are
 - Game comonads (Abramsky-Dawar-Wang, arXiv 1704.05124) [abstract]: Duplicator's winning strategies in the existential
   k-pebble game are co-Kleisli morphisms; isomorphism there is equivalence in k-variable counting logic; coalgebras
   characterise treewidth. Arboreal categories (Abramsky-Reggio, arXiv 2102.08109; overview arXiv 2407.00606) [abstract]: an
   axiomatic setting with pebbling, Ehrenfeucht-Fraisse and bisimulation comonads as instances; applications
   named there: homomorphism-counting theorems and equi-resource preservation theorems.
 - Sheaf / cohomological consistency (O Conghaile, MFCS 2022, arXiv 2206.15253) [abstract]: CSP and structure isomorphism as
   existence of global sections of presheaves; k-consistency and k-Weisfeiler-Leman as computable subpresheaves;
   Cech cohomology gives polynomial-time algorithms extending both.
 - Counting width and its equivalents [review]: bounded width of a CSP template is equivalent to bounded counting
   width (Atserias-Bulatov-Dawar 2009 with Barto-Kozik); Weisfeiler-Leman levels correspond to Sherali-Adams levels
   (Atserias-Maneva; Grohe-Otto); counting width bounds give sum-of-squares level bounds (Dawar-Wang); see also
   Atserias-Ochremiak. So this family of invariants is tied to LP / SDP hierarchies and to proof complexity.
 - CSP algebra [recalled / review]: complexity of CSP(A) is governed by polymorphisms; dichotomy (Bulatov; Zhuk): for
   core templates, tractable iff a weak near-unanimity polymorphism exists, else NP-complete; promise CSP via
   minions (Barto-Bulin-Krokhin-Oprsal).
 - Symmetric circuits (Anderson-Dawar, arXiv 1401.1125) [abstract]: uniform families of symmetric circuits with majority
   gates define exactly the queries of fixed-point logic with counting. [review]: inexpressibility in that logic
   gives only P-UNIFORM circuit bounds; non-uniform bounds need counting width (the Weisfeiler-Leman dimension).
   Overview to cite: Dawar, "Limits of Symmetric Computation", ICALP 2024 [review].
## 2. Lower bounds proved with them (each against one symmetric device or one algorithm family)
 - k-consistency / Datalog and k-Weisfeiler-Leman / counting logic: fail on systems of linear equations over finite
   fields and on Cai-Fuerer-Immerman structures [recalled].
 - Symmetric arithmetic circuits (Dawar-Wilsenach, arXiv 2002.06451) [abstract]: "unconditional exponential lower bounds on the
   size of any symmetric circuit for computing the permanent"; polynomial-size symmetric circuits for the determinant
   in characteristic zero. [review, precision]: the permanent bound is for characteristic 0 under simultaneous
   row-and-column symmetry and for characteristic not 2 under separate row and column symmetry. Under the stricter
   symmetry of arXiv 2107.10986 [abstract] the determinant itself needs exponential size. Further: rank circuits
   (Dawar-Wilsenach), Dawar-Graedel-Lichter 2023, Dawar-Pago-Seppelt 2026 [review; titles not checked by me].
 - Rank logic (Lichter, arXiv 2104.12999) [abstract]: Cai-Fuerer-Immerman isomorphism over Z_(2^i) is not definable in rank logic
   "even if the base graph is totally ordered"; Choiceless Polynomial Time defines it.
 - Affine relaxations for CSPs (Lichter-Pago, arXiv 2407.09097) [abstract]: Z-affine k-consistency, BLP+AIP, BA^k and CLAP "do not
   solve all tractable and not even all Maltsev CSPs"; cohomological k-consistency "correctly solves our
   counterexample but fails on an NP-complete template". [review]: that is their Theorem 1.3, in the latest version
   for every k in o(n); the question whether cohomological k-consistency solves all tractable CSPs is posed in the
   paper; Chan-Ng (STOC 2025) is independent work; singleton-AIP and C(BLP+AIP) remain candidates (Zhuk, arXiv 2509.18434).
 - NOT in this list (corrected from version 1): Choiceless Polynomial Time. No lower bound against it is known
   for any problem in P [review]; it is "currently the only candidate logic for capturing PTIME" (Pago, arXiv 2107.03778
   [abstract]; [review]: that preprint is superseded by arXiv 2401.07147 and 2302.05426; an unrefereed December 2026 manuscript, arXiv 2612.21673,
   claims a separation of an extension of it from P: a claim, not used here).
## 3. Where they stop
 - The comonadic work reorganises model-comparison games; I found no separation obtained by it that games did
   not already give [my reading of abstracts]. For Ehrenfeucht-Fraisse methods, Chen-Flum (ECCC TR13-065) note that for
   P != NP or NP != co-NP "no progress has been achieved using it" [search summary].
 - Every bound above is against computation that respects a symmetry group. Where the obstacle disappears:
   on ORDERED structures, and on classes with excluded minors (Grohe 2017) [review], fixed-point logic with
   counting captures P. CORRECTION: version 1 said "small colour classes"; that is wrong: Cai-Fuerer-Immerman graphs
   have colour classes of size at most 4 and are exactly where counting logic fails, and for Choiceless
   Polynomial Time bounded colour classes are open beyond the abelian and dihedral cases (arXiv 2010.12182) [review].
 - "No logic captures P" would imply P != NP [recalled], so it is at least as hard; limits of single logics say nothing.
## 4. Relation to the walls on our map (corrected)
 - This is not a new kind of wall. It is the RESTRICTED-MODEL kind of side-project459_workdir/NOTES.md (its row I and
   the "model" column): symmetric devices in place of monotone ones. The equivalences of Section 1 tie it to
   LP / SDP hierarchies and proof complexity, which are already neighbours of our map.
 - Transfer from symmetric to general computation (corrected from "none known"): NO WORST-CASE transfer is known.
   The counterexample to a naive transfer is the Cai-Fuerer-Immerman / linear-equations family: in P, hard for
   symmetric circuits. An AVERAGE-CASE transfer exists [review]: Atserias-Dawar-Ochremiak (arXiv 1901.07825, J. ACM 2021) show
   polynomial-size symmetric linear programs are equivalent to symmetric threshold circuits (non-uniform
   counting logic), and on random uniform graphs these are as powerful as general Boolean circuits; there
   the Cai-Fuerer-Immerman methods have no grip. Also, Yannakakis's symmetric extended-formulation bounds were later
   proved without the symmetry assumption (Rothvoss) [review], a case where a symmetric bound was the first step
   to a general one in a different model (extended formulations, not circuits).
 - Outcome for the map: no face of P versus NP here avoids our walls. What the area offers is (i) a large,
   well-developed restricted model with exponential unconditional bounds for explicit problems, and (ii) one
   precedent (extended formulations) where the restriction was removed. Whether (ii) has any analogue for
   circuits is not a project I can state concretely.
## 5. What the review changed (six points, all taken)
 1 the wrong "small colour classes" sentence; 2 "no transfer" replaced by "no worst-case transfer; an average-case
 one exists" and the determinant sentence replaced by the Cai-Fuerer-Immerman counterexample; 3 the Lichter-Pago details and
 the removal of Choiceless Polynomial Time and of the CSP algorithm result from "exponential bounds"; 4 the
 characteristic and uniformity precisions; 5 the missing literature and "not a new wall type"; 6 the superseded
 preprint and the unrefereed 2026 claim. Sources of the review: its scratch directory rev460 (not read by me).
