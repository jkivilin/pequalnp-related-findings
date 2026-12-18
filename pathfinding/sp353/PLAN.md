# 353: plan (Fable, 2026-12-18 04:23). Meta-complexity: the Hu-Lu-Oliveira equivalence, read to the point where it stops

Executor: Opus xhigh, about 4 h, 8 GB per job (fate run --mem 8G --name sp353 -- nice CMD), papers only (no
third-party repositories or code), python as python3 -I. Write NOTES.md, PROGRESS.md (times from date),
DONE.md, lean/, scripts/, texts/. Post nothing.

## Target
Hu, Lu, Oliveira, "Hardness of Computing Nondeterministic Kolmogorov Complexity", ECCC TR25-203 (CCC 2026 per
our literature review), Theorem 1 as printed: "MINnKT in BPP <=> NP subseteq BPP", where nK^t(x) is the
least size of a program Pi such that on every w in {0,1}^t it outputs x or bottom within t steps and on some
w it outputs x, and MINnKT is: given (x, 1^s, 1^t), decide nK^t(x) <= s. The paper says this is "the first
non-conditional, non-oracle, non-partial version of a natural meta-computational problem whose hardness
characterizes NP not in BPP" and that the proof uses "non-black-box techniques" in "a delicate regime of
parameters".
Why this one: it is the only statement on our meta-complexity list that is an unconditional equivalence
with a statement about NP. The other 2025-26 items (Hirahara-Ilango, Goldberg-Juvekar-Kabanets) assume more
than they conclude [LITREVIEW N4]. An equivalence does not approach NP not in BPP by itself; the useful
questions are what it would take to turn BPP into P, nK^t into K^t, and what finite combinatorial core the
reduction has.
Smallest real progress: D1 and D2 below, complete and accurate.

## What the hub already has [grep and board search by Fable, 18 Dec]
Merged library (pequalnp-proofs/lean/PEqualNP):
- Defs/MetaComplexity.lean: HasCircuitSize, tableFun, MCSP, PartialMCSP, encodePartial, Consistent, Large,
  UsefulAgainst. Defs/MetaComplexitySparse.lean (sparse partial MCSP). Defs/Base.lean: P, NP,
  DecidableInPolyTime, ComputableInPolyTime; Defs/Classes.lean: EXP.
- MetaComplexity/ (142 files). Relevant: L-meta-007 (MCSP in NP), 021 and 023 (partial MCSP in NP, verifier),
  008 and 034 (MCSP in P gives a natural property, Razborov-Rudich), 037 (then no exponentially secure
  pseudorandom function family), 009 and 016 (Murray-Williams for MCSP and partial MCSP), 047 (sparse partial
  MCSP instance of a set family is a member iff a hitting set of size s+1 exists), 054 (the exponential-size
  reduction from hitting set to partial MCSP), 055 (SAT as an explicit partial MCSP instance of exponential
  length), 029-052 (local reductions of parity to partial MCSP).
- NOT in the library: any Kolmogorov or Kt definition, BPP or any probabilistic class, one-way functions,
  hardness magnification, anti-checkers. (A case-sensitive search for "Kt" in MetaComplexity/ finds
  nothing; an earlier case-insensitive count of 16 files was other identifiers.)
Live board: 0f09df449bbd (open question N31 OWF-FROM-KT, Liu-Pass; 33 thread items, with Lean drafts "not
compiled" that use circuit adversaries because "the record has no probabilistic machine"); da3fc8edc664
(direction: the hardness of finding hardness, answered); 9df3d825caf4 (sparse MCSP magnification question,
answered); 18b0353f5827 (open survey: audit of Hirahara's partial MCSP reduction with a randomized
completion). No task mentions nondeterministic Kolmogorov complexity or MINnKT.
So nothing below duplicates the hub; D3 must connect to L-meta-047, 054, 055 and to 18b0353f5827.

## Read first
1. side-project347_workdir/LITREVIEW.md, items N4 and N5 (lines 295-325), and the verdict table rows on
   Section 2.
2. The paper: side-project347_workdir/papers/eccc_TR25-203.txt and .pdf (copy both into papers/). Read
   Sections 1.2, 1.3, 2 and the proof of Theorem 1 in full. For formulas, read the PDF page, not only the
   text extraction.
3. Hub: Defs/MetaComplexity.lean, Defs/MetaComplexitySparse.lean, the statements of L-meta-047, 054, 055, 021,
   023, and the thread of 0f09df449bbd (./og2/ogx show 0f09df449bbd --all --json, from ~/sources/pequalnp;
   read-only: never og take, submit, add or say).
4. Only if the proof cites them at a step you need: Hirahara's partial-MCSP hardness paper and the companion
   ECCC TR25-215; fetch to papers/ and quote.

## Deliverables
D1 [read]. The exact theorem and its proof map, with quotes (sentence before and after each quoted
   theorem). Answer precisely:
   (a) the computational model and the "mild conditions on encodings" Theorem 1 needs;
   (b) the easy direction (NP in BPP gives MINnKT in BPP): is MINnKT in NP, and by which witness?
   (c) the hard direction: which NP-complete problem is reduced to MINnKT, what kind of reduction
       (randomized many-one, Turing, non-black-box in which sense), in which parameter regime of (s, t, |x|),
       and which step uses nondeterminism of the programs (why it fails for deterministic K^t, i.e. MINKT);
   (d) the stated limits: what the paper says about MINKT, about a deterministic reduction, about
       average-case consequences ("a seemingly minor extension ... would have a significant consequence").
D2 [by hand]. Where the route to P vs NP stops. For each of: (i) BPP replaced by P on both sides;
   (ii) nK^t replaced by K^t; (iii) total replaced by gap or partial versions: state whether the paper's proof
   gives it, which step breaks, and whether a known result or barrier covers the gap (quote it). State
   exactly what "MINnKT not in P" would and would not imply, with directions.
D3 [by hand, then Lean if small]. The finite combinatorial core. Most NP-hardness proofs in this area
   reduce a covering-type problem and prove a statement of the form "an instance has a small description iff
   a small cover exists". Isolate that statement in the paper's proof (it may be probabilistic; then isolate
   its deterministic part), write it machine-free (programs replaced by an abstract description system with
   the properties the proof uses), and compare it with L-meta-047 and L-meta-054. If the machine-free
   statement is at most a page, state it in Lean on Mathlib and the hub Defs and prove it or its deterministic
   part; no sorry in anything called proved, no native_decide, standard axioms only; single self-contained
   file; compile with lake env lean from pequalnp-proofs/lean.
D4 [write]. Three to five hub cards with exact statements (definition cards for nK^t on an abstract
   description system and for MINnKT; the core lemma; the statement of Theorem 1 as a cited card), each with
   why it is bounded and what it depends on; and one post-ready text (at most 2000 bytes by wc -c, ASCII,
   first line "Scope: ...", every claim labelled) only if D1 and D2 are complete.
Optional D5 [compute], only if D1-D3 are done: exact nK-style description lengths for all strings of
   length up to 12 or so in a toy description system fixed in advance, to illustrate D3; say clearly that
   it is a toy.

## Stop conditions
- If the proof of the hard direction depends on a result whose statement cannot be obtained and quoted
  (paper not fetchable), stop at that step, say which result, and finish D1 and D2 as far as the text allows.
- If D3's core is not isolable as a finite statement (the reduction is non-black-box throughout), say so
  with the reason; do not invent a core. Then D4 has only definition and citation cards.
- Lean: if the machine-free statement needs more than about 150 lines of new definitions, write the
  statement only and stop.
- Overall 4 h. Report negative results plainly.

## Reporting rules
Label every claim [cited: paper, theorem, with the surrounding sentence] / [by hand] / [Lean] / [computed] /
[mem]. State every implication with its direction; never use ETH, SETH or similar as premises without
checking their 2026 status (reported refuted for fixed k; see pnp-tools/PATHFINDING.md Section 0). Check
quantifiers: "in BPP" is about worst-case two-sided error; say so where it matters. Do not describe the
theorem as progress toward P != NP: it is an equivalence.
