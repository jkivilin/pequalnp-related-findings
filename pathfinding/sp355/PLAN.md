# 355: plan (Fable, 2026-12-18 05:29). Which meta-complexity characterizations relativize the way HLO's did?

Executor: Opus xhigh, about 4 h, papers only (no third-party repositories or code), python as python3 -I.
Write NOTES.md (the table plus one section per result), PROGRESS.md (times from date), DONE.md, texts/.
Post nothing.

## The pattern (from project 354; read side-project354_workdir/WRITEUP.md first)
A theorem "X in BPP => NP in BPP" (or => no one-way function, or => an average-case statement) whose proof
uses the algorithm for X only through calls on instances it constructs, or as a distinguisher that a short
description can simulate, usually gives an oracle statement: "the conclusion holds with a BPP^X machine".
From that, circuit forms follow: "X in P/poly => NP in P/poly", and often an equivalence. In 354 the direct
non-uniform proof failed (the description would contain a circuit) while the oracle proof worked, and the
P/poly form was not in the paper. The question here: for which other results is that so?

## Candidates (theorem numbers marked [mem] are from Fable's memory and MUST be replaced by the printed ones)
Papers already in side-project347_workdir/papers/ or side-project354_workdir/papers/ are marked (have).
1. Hu-Lu-Oliveira, ECCC TR25-203 (have), the statements other than Theorem 1: the conditional and gap forms
   ("Gap-Cond-MINnKT in prBPP <=> NP subseteq BPP", Section 1.2.3), the average-case Theorems 2 and 3, and the
   probabilistic version MINpnKT (Appendix C, Theorem 9 / Theorem 61), whose proof has the same sentence
   "We can store the program of D in the description" (p. 58). 354 did not check these.
2. Goldberg-Hu-Lu-Lyu-Oliveira, ECCC TR26-253 (have): the characterization of worst-case to average-case
   equivalence for PH by an implication between gap versions of MINpKT^PH (Theorems 1.1, 1.3). The paper
   itself discusses which parts relativize; quote it.
3. Goldberg-Hu-Lu-Lyu-Oliveira, ECCC TR25-215 rev. 1 (have): "MnKtP not in SIZE[poly] iff NEXP not subseteq
   SIZE[poly]" (p. 4). Already in circuit form; a baseline row, and a source of the authors' own wording.
4. Hirahara, "NP-hardness of learning programs and partial MCSP", ECCC TR22-119 (have): a genuine randomized
   reduction. Expected: the circuit form is immediate. Baseline row for "evident".
5. Liu-Pass, arXiv 2009.11514 (have): one-way functions exist iff K^t is mildly hard on average. Check both
   directions: how the K^t heuristic is used to invert, and whether a non-uniform (circuit adversary) version
   is stated by the authors.
6. Hirahara-Nanashima, ECCC TR26-052 (have): "A sharp characterization of Pessiland" (NP hard on average
   iff approximating minimum description length is hard on average; no one-way function iff it is easy
   within O(l)). Check how the average-case algorithm is used.
7. Liu-Mazor-Pass, ECCC TR26-051 (have): the statement about Gap-pMK^tP not in P/poly and disjoint NP pairs;
   it is already non-uniform; record its form and hypotheses.
8. Hirahara, "Non-black-box worst-case to average-case reductions within NP" (FOCS 2018; fetch the ECCC or
   journal version, paper only): DistNP in AvgP gives a GapMINKT / GapMCSP algorithm. This is the classical
   NON-black-box argument; expected outcome "does not relativize in the 354 sense", with the step named.
   It is the control for the method.
Optional ninth row if time allows: Ilango, ECCC TR23-165 (have): SAT reduces to MCSP with a random oracle.
Relevance to NP is the reason for this choice: rows 1, 2, 4, 8 conclude statements about NP or PH; rows 5,
6 about one-way functions or average-case NP; rows 3, 7 are baselines in circuit form.

## Procedure per result (modelled on 354)
P1 [read]. The exact theorem with all hypotheses, the model of computation, and the sentence before and
   after. Use the PDF page where a formula matters.
P2 [read]. Every place the easiness hypothesis ("X in BPP", "X easy on average", "no one-way function") is
   used in the proof: list them with page and sentence.
P3 [by hand]. Classify each use: (a) black-box call on constructed instances; (b) a distinguisher or
   subroutine that is then simulated inside a short description or a sampled program; (c) the algorithm's
   code or running time enters a quantity that defines the problem X itself (then an oracle would change X:
   circular); (d) used on instances produced by the algorithm's own output (adaptive self-reference);
   (e) other, describe.
P4 [by hand]. If only (a) and (b) occur: state the oracle version precisely (which machine gets the oracle,
   adaptivity, one- or two-sided error, exact or promise oracle, worst-case or average-case oracle), and
   derive the circuit statement that follows, with its direction and its converse if one exists.
   If (c) or (d) occurs: say "does not relativize at step ...", quote the step, and say what weaker
   statement survives. Do not go line by line through a whole proof as 354 did; stop at the level where
   the classification is justified by quoted sentences, and mark the row "sketch-level".
P5 [read]. Known-results check: is the oracle or circuit form stated in the paper itself, in its follow-ups
   or in the standard background (Allender-Buhrman-Koucky-van Melkebeek-Ronneburger "Power from random
   strings"; Allender-Das on SZK and MCSP; Ko; Hirahara's surveys)? Search the papers at hand and run at
   most two web searches per row; record the queries. Mark each row: stated (where) / stated in weaker form
   / not found.
P6 [write]. One table row: result | hypothesis and conclusion | how the hypothesis is used (a-e) |
   relativizes: yes / no + where / unclear | circuit statement that follows, with direction | in print?

## What makes a row interesting, and what is merely evident
Evident: the result is a reduction in the ordinary sense (row 4), or the paper already states the circuit
or oracle form (rows 3, 7). Record and move on.
Interesting, in decreasing order:
1. The direct non-uniform proof fails for a nameable reason but the oracle version works, and the circuit
   form is not in print (as in 354). This is the only kind worth a separate note.
2. The oracle version FAILS at a nameable step (types c, d): it shows the non-black-box part is essential,
   and says exactly where. Row 8 should be of this kind; if another row is, that is a finding.
3. The oracle must be average-case or promise, and the circuit statement needs an extra hypothesis.
My expectation, honestly: most rows will be evident or already stated; one or two of the HLO-family
statements (rows 1, 2) may be of kind 1; rows 5 and 6 are most likely already stated in non-uniform form by
their authors. A table with zero rows of kind 1 is an acceptable and likely outcome.

## Stop conditions
- A paper that cannot be read (not at hand and not fetchable): mark the row "not read", do not fill it from
  memory.
- If classifying a use needs more than about 30 minutes of proof reading, mark the row "unclear" with the
  page reached.
- No row may claim "relativizes: yes" unless P2 lists every use of the hypothesis with a quote.
- No claim of novelty anywhere; "not found in ..." with the list of places searched.
- Overall 4 h; finish the table with whatever rows are complete.

## Deliverables
NOTES.md with the table and per-row sections; DONE.md; texts/table.txt: a post-ready text (at most 2000
bytes by wc -c, ASCII, first line "Scope: ...", every claim labelled) containing only rows whose P2 is
complete, naming the authors of each proof, and saying which circuit forms are already in print.

## Hub state [Fable, 18 Dec]
Our posts on da3fc8edc664: eac8950a (reading of HLO Theorem 1), 6c40b3a1 and 63b040c0 (oracle reading
confirmed). Open hub question 0f09df449bbd (one-way functions from K^t, Liu-Pass) is related to row 5: read
its thread first and do not repeat it. The merged library has no probabilistic or oracle machines, so
nothing here is for Lean.
