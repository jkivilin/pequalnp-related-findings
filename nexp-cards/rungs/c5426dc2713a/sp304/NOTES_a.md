# 306 (a): literature check for the 304 census notes

Done 2026-12-14, 22:11-22:15 local. Six web searches (summaries) and one paper read as text:
Fortnow and Klivans, "NP with Small Advice" (lance.fortnow.com/papers/files/fk.pdf; copy and pdftotext output in
papers/fk/). One page read through the fetch agent: Complexity Zoology, class relations
(math.ucdavis.edu/~greg/zoology/relations.html). Buhrman-Homer, IKW and Fortnow's surveys were NOT read; what is
said about them below comes from the Fortnow-Klivans text or from search summaries.

## Q1. Is "S iff EXP^NP inside NEXP/poly" known?
Not found stated. But the one-round case of Proposition 2 is a known theorem with the same proof:
Fortnow-Klivans, as printed: "Theorem 15 (Buhrman) EXP^NP_|| ⊆ NEXP/poly. Proof: Fix an EXP machine M and let
Q_n be the union of the set of all queries to SAT made by M(x) on all x of length n. Our advice a_n is
|Q ∩ SAT|. Our NEXP machine on input x and advice a_|x| works as follows: Compute Q_|x| and guess which of the
a_|x| formula are satisfiable and guess their satisfying assignments. If the advice is correct and we have
guessed the assignments then we know which queries made by M(x) are satisfiable and we just simulate M(x) with
those answers." (Reference [5] there: "H. Buhrman. Personal Communication.")
They use it for "Theorem 16 (Roy) NEXP not in P^NP_||/log" and write "NEXP/poly = P^NP_||/poly".
So Proposition 2 (polynomially many rounds) is Buhrman's argument repeated round by round; it should be credited.

## Q2. Is an oracle with E^NP not inside NEXP/poly known?
The Complexity Zoology lists it: in its section "EXP^{NP}: EXP with NP oracle", "Best separations: [Hel86]
∃X: [BPQP]X ⊈ EXP^{NP}X ⊈ [NEXP/poly]X", and in the section "NEXP/poly", "Best separations: ∃X: ... [EXP^{NP}]X
... ⊈ NEXP/poly X" (no citation). The page says its lists are compiled with automatic inference ("following
all of the robozoologist's inferences leads too many citations") and that each assertion may use a different
oracle. I could not tell which paper the second non-inclusion comes from; the tag Hel86 (Heller, Information
and Control 71, 1986) may belong to the first one. So: the statement is recorded; a source with a proof was not
found; the proof in the 304 notes stands as our own.
A search summary (not verified) says a Heller oracle makes the class Delta_2^EXP equal to a probabilistic
polynomial-time class. Relative to such an oracle EXP^NP would have small circuits and S would hold, the first
row of the table in the 304 notes; with our oracle (S fails) both behaviours occur in relativized worlds.

## Q3. Is "EXP^NP not in P/poly implies NEXP not in P/poly" stated as open?
Not found, neither as open nor as known. What was found:
- Fortnow-Klivans, as printed: "Buhrman and Homer [8] showed that if EXP^NP ⊆ EXP/poly then EXP^NP = EXP and
  Buhrman, Fortnow, and Pavan [7] showed a weak relativization of Impagliazzo et al. [13], namely that for any
  A ∈ EXP, NEXP^A ⊆ P^A/poly implies NEXP^A = EXP^A".
- Search summaries: a note by Bourke on Karp-Lipton collapses for the exponential hierarchy quotes
  Buhrman-Homer as EXP^NP in P/poly implies EXP^NP = Sigma_2^P ∩ Pi_2^P; Williams's list of estimated
  likelihoods discusses EXP^NP versus BPP and oracles making them equal. Neither was read.

## What changes in the 304 texts
1. Credit: the positive special case is Buhrman's theorem (Fortnow-Klivans, Theorem 15) for one round.
2. A consequence that I had not written and that needs no hypothesis: by Buhrman's theorem and line (3) of
   Proposition 3 applied to parallel queries,
       NEXP not in P/poly  iff  EXP^NP_|| not in P/poly  iff  EXP^NP with polynomially many rounds not in P/poly.
   (If NEXP is in P/poly then NEXP/poly is in P/poly, and the bounded-round classes are inside NEXP/poly.)
   This follows in two lines from the quoted theorem, so it is presumably folklore; I did not find it stated.
3. The oracle statement is recorded in the Zoology; ours is an explicit proof. "May be known" becomes "is
   listed there without a traceable proof".
Nothing in Propositions 1-4 or Theorem 5 has to be withdrawn.
