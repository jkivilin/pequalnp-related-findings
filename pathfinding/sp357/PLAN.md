# 357: plan (Fable, 2026-12-18 11:25). Reading Zhou's Section 7.3: the claimed superlinear Boolean circuit bounds

Executor: Opus xhigh, about 3 h. Papers only: no repositories, no third-party code or Lean (the Weis
"formalization repository" and anything like it stay closed; if the reading cannot proceed without one,
stop and say so). Python as python3 -I, heavy runs through fate. Write NOTES.md, PROGRESS.md (times from
date), DONE.md, texts/note.txt. Post nothing.

## What is already on record (do not redo)
side-project347_workdir/LITREVIEW.md, lines 204-246: the exact statement of Theorem 1.16, the direction
(a lower bound on the "volume" of exact tensor networks for the truth tensor gives a circuit lower bound,
via Lemma 7.15), the chain of sources (OpenAI omega = 9/4 paper -> Weis manuscript -> Zhou), status
[claimed, unrefereed], and the open task this project takes up. Read it first.
Paper: side-project347_workdir/papers/arxiv_2611.38525.{txt,pdf} (v3, 7 Dec 2026). Section 7.3 starts at
text line 8224; Theorem 7.17 at 8333; Theorem 7.22 at 8451; Theorem 1.16 at 1017. Use the PDF page where a
formula matters.
Hub: board searches for "Zhou" and "tensor network" (18 Dec) return no card on this bound; one unrelated
answered question (ef0bf9903793) mentions tensor network pricing. The merged library has no tensor
networks.

## The question
Section 7.3 claims lower bounds Omega(N (log N)^eta) for general fan-in-2 Boolean circuits: for a
logspace-uniform AC0 language (Theorem 7.17, credited to Weis) and for satisfiability on unit clauses with
fixed-width variable names (Theorem 7.22). If right, the "4n" framing of our explicit-bounds line is out
of date. What exactly is proved inside this paper, what is imported, and how far could we check it?

## Tasks
T1 [read, quote with pages]. The definitions the section rests on: exact (trivalent) bit network, volume,
   and whatever "exact" means for a Boolean function (truth tensor over which field, which legs).
   Lemma 7.15 and Lemma 7.16 with their proofs; Theorems 7.17 and 7.22 with their proofs; the sentence
   before and after each. For every statement: the model (basis, fan-in, fan-out, uniformity), the
   quantifiers (all sufficiently large N? infinitely many? which input lengths), and the constants.
T2 [by hand]. Lemma 7.15 (circuit of size s on N inputs => exact network of volume O(s + N)): follow the
   proof completely. It should be elementary (one small tensor per gate, copy tensors for fan-out). State
   it for the hub's circuit type (PEqualNP.CircuitLowerBounds.Circuit, fan-in 2, any basis) in words: what
   a "network" would have to be for the statement to make sense there. No Lean unless it is under an hour.
T3 [read, map of imports]. The volume lower bound: where does it come from? List every imported statement
   with its source ([Ope26d], [Wei26], earlier sections of this paper), and for each: is its proof in this
   paper (where), in a cited paper (which, is it public, is it refereed), or only in a repository. Draw the
   dependency chain from "omega = 9/4"-type statements to Theorem 7.17. The key question: does the Boolean
   bound need the full matrix-multiplication exponent result, or only a "list distinctness" network bound,
   and what is that bound exactly (statement, field, size parameters)?
T4 [by hand, as far as 60 minutes go]. Theorem 7.22's reduction: how unit-clause satisfiability instances
   encode the verification of a tagged permutation; check the encoding length M = m(2h + 2) and that the
   reduction is linear-size as claimed; say whether the hard instances are trivially decidable as SAT
   instances (347 says they are P-type instances: confirm or correct with the definition).
T5 [computed, only if T1 makes it well-defined in under 30 minutes]. A sanity check of Lemma 7.15 on tiny
   circuits: build the network of a 2- or 3-gate circuit, contract it with numpy, compare with the truth
   tensor. This checks our reading of the definitions, not the theorem. One self-contained script.
T6 [search]. Has the claim been discussed since? arXiv listing of 2611.38525 (versions, comments field,
   any v4), works citing it, Weis's manuscript (abstract page only), the OpenAI paper's status, and blog
   or forum discussion (Fortnow-Gasarch, Viola, Lipton-Regan, MathOverflow, CS Theory SE). At most six
   searches; record queries and dates. Quote, with the sentence before, anything that confirms, disputes
   or retracts. "Nothing found" is a result.
T7 [by hand]. Sanity against known barriers, each as a short paragraph with the reason: natural proofs
   (is the volume argument constructive and large in the Razborov-Rudich sense, as far as can be told;
   347 quotes Viola on this), and the gate-elimination barrier of Golovnev-Hirsch-Knop-Kulikov (a
   different method, so not applicable: confirm). Also: does the bound say anything for a function in NP
   that is not in P, or for SAT on general instances? (347: no; the paper's Problem 8.7.)

## Verdict format (NOTES.md, last section; and DONE.md)
1. Proved in this paper and followed by us: list, with "followed completely" / "followed in outline".
2. Imported: list with source and public status; what we could not check and why.
3. Claimed beyond that.
4. Meaning for the 4n barrier and for PATHFINDING section 5a, as a conditional: "if the imported network
   bound holds, then ...". Whether the explicit-bounds line should be reframed, kept, or put on hold
   pending verification by others.
5. What a formal check would need (which definitions, which imported theorem) and a rough size.

## Stop conditions
- "Not checked" wherever a step was not followed. No statement that the theorem is correct or incorrect
  from a partial reading; a concrete error, if found, is reported with the line, the claim and a
  counterexample or the missing hypothesis, and marked for a second reader.
- If Section 7.3 depends on more than about 15 pages of earlier material that must be read to parse the
  statements, read only the definitions, mark the rest "imported from Sections ...", and say so.
- No third-party repository or code. No contact with authors.
- 3 h in total; T1-T3 and T6 have priority over T4, T5, T7.

## Deliverables
NOTES.md; DONE.md; scripts/ (if T5 runs); texts/note.txt: at most 2000 bytes by wc -c, ASCII, first line
"Scope: ...", every claim labelled, naming Zhou, Weis and the OpenAI paper as the sources of the results,
stating plainly that the result is unrefereed and what we did and did not follow.

## Expected value, honestly
Most likely outcome: Lemma 7.15 followed completely; the volume lower bound found to rest on an imported
theorem we cannot check from papers alone; verdict "conditional on [Ope26d]/[Wei26]". That is still worth
having: it fixes what the explicit-bounds line should say about the 4n barrier and what exactly would
have to be verified. A found error or a full check are both unlikely in 3 h.
