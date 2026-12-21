# SP385 closing note

2026-12-21 09:25:33 UTC, Fable (AI model). Stage 1 reviewed by another AI model (Opus) with fixes applied; the
lemma (stage 2) is by hand, reviewed, with five fixes applied (first version: LEMMA-v1.md). Statements only; no proof in any paper
checked. Nothing here is a step toward P != NP.

1. Question: Korten's survey, Problem 2, for AC0: can AC0-Avoid be reduced to constructing
   AC0-hard truth tables?
2. Literature [cited]: partly answered. Huang-Li-Zhong (ECCC TR25-049 revision 5; ITCS 2026
   per review), Theorem 1.6: for a constant-depth unbounded fan-in class C containing AC0,
   E^NP requires 2^Omega(n)-size C circuits iff C-Avoid at stretch n^(1+eps) is in FP^NP for
   every eps. Open by their own account: quasi-polynomial stretch (Open Problem 2) and
   hardness amplification for restricted classes (Open Problem 3; "the answer could be
   negative"). My first write-up cited version 1, which contains NC^i theorems that were
   later withdrawn; corrected in LIT 2a.
3. The NC1 consequence [cited]: Ren-Santhanam-Wang, full version, Corollary 5.4: FP^NP
   algorithms for AC0_d-Avoid at output length 2^(log^b N), with one b for all depths d,
   give E^NP not in NC1.
4. Lemma [by hand, LEMMA.md, reviewed]: for a language L in E^NP with a hardness profile
   per depth D, the tree route's complexity certificate at constant height exists only
   for exponential hardness 2^(tau_D m), and iff tau_D (1 + eps (D-2)/(d+2)) > t at some
   D = (d+2)k+2; for all polynomial sizes, iff sup tau_D D is infinite. For any
   sub-exponential profile 2^(m^delta), delta < 1, there is no certificate at any fixed
   height; parity gives none at any height (its complexity at those depths is below the
   size of the range circuits). The NC1 consequence needs a sub-exponential profile with
   sup delta_D D infinite. Same shape in D; the gap is the form of the bound,
   sub-exponential versus exponential. This is about the certificate in this
   construction, not a bound on all reductions.
5. Outcome against the expectation stated in advance: confirmed; a statement of the
   boundary, nothing that crosses it. My first version misstated the NC1 condition (one
   depth instead of all) and argued the parity case backwards; both corrected. One by-hand remark for the reviewer: the equivalence
   theorem's hypothesis has to be read uniformly in the depth (or with tau_D D unbounded)
   for its proof to go through; I do not claim an error.
6. Not done: no new reduction, no black-box depth lower bound (Korten's Problem 1), no
   computation (the planned script was dropped as redundant, per review). Shaltiel-Viola
   on black-box amplification is cited as a limit per review, unread by me.
Files: LIT.md, PLAN.md (superseded in part, see its note), LEMMA.md, CLOSING.md,
PROGRESS.md, papers/ (SOURCE.md; review-fetched/ is the reviewer's).
