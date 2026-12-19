# Pathfinding stocktake for 375 (Fable, 2026-12-19, after sp365-374)

Rule kept throughout: "ETH is false" and "VP != VNP" are claims of two labs, read by us at
statement level (373, 374), never premises. Labels: [ours] = in our notes of today;
[by hand] = my judgement now, not checked.

## What today changed in the map
- Proof complexity, decoder line: parked (366 ceiling, 368 construction limit).
- Negation-limited circuits: the curve and the method ceiling are written down (369); the
  open item is thin interpolation; the experiment (371) is suggestive only and its candidate
  does not touch the n^D against 2^(O(D)) question.
- Magnification: the uniform theorem (370) asks for a lower bound for one specific problem
  where only a diagonal, non-explicit bound is known; conclusion weaker than P != NP.
- Explicit bounds: (49) traced to its source (372): five imported statements of unrefereed
  manuscripts; one of them (the "exact batch" bound) would by itself give n^(1+delta) for a
  parity-P function if characteristic 2 "has ports".
- The two big claims read at source (373, 374): statements faithful; ETH proof core
  re-derived in part; VP != VNP proof not followed; no build.
One thing stands out across 372-374 [by hand]: all three places where a 2026 manuscript
claims a superlinear NON-UNIFORM lower bound by something other than rank or restriction use
the same device: compress a tensor network or computation by "port"/"contracting"
identities, then diagonalize (a program runs the compressed evaluator on itself and adds
one). OpenAI [C] Thm 12.1 ("exact batches"), OpenAI "VP and VNP are different" ("diagonalize
even against degenerating nonuniform circuits"), Anthropic vp-vnp contracting case
("accelerators ... diagonal argument: there are none"). And the Anthropic paper says in one
sentence why this does not reach Boolean circuits: "Nor can a large Boolean circuit take the
place of the program that the contracting case refutes, since we know no way to run it
faster than gate by gate" (vp-vnp paper, Section 2.5).

## Candidates (at most three)
### Candidate 1 (the only one I would call qualifying): the compress-then-diagonalize device, read at source
Step. Read [C] Sections 12-15 (in hand, side-project372_workdir/papers) and the contracting
case of the Anthropic vp-vnp paper (Appendices G-J, in hand) for one question each:
(i) exactly what is diagonalized against (which model, which resource, what "batch" and
"accelerator" mean), (ii) which property of the computed object lets a small non-uniform
device be compressed (the port or contracting identities), (iii) where counting (GapP, signed
path counts, "add one") is used and whether an existential (NP-type) acceptance could take
its place, (iv) whether the argument survives when the device may contain oracle gates of
small fan-in. Output: a proof map with quotes, and a yes/no/not-determined for (iii) and (iv).
What success would show. For (iii): whether the device is inherently a counting device
(then it bounds GapP- or parity-P-type functions only, and Zhou's Problem 8.7 for NP stays
untouched) or whether some part of it is model-independent. For (iv): 370 and 346 name as the
reopen condition for magnification "a lower-bound technique that provably fails in the
presence of small fan-in oracle gates"; a diagonal argument is the natural candidate for
such a technique, and this would say whether these manuscripts contain one.
Direction. Everything stays conditional on unrefereed manuscripts: IF characteristic 2 has
ports AND [C] Thm 12.1 holds THEN a parity-P function needs circuits of size n^(1+delta)
(372, one-way). A "yes" in (iv) would be a statement about a proof technique, not a lower
bound; it would not by itself meet any magnification threshold, because the thresholds are
for specific problems (sparse NP languages, MCSP variants) and this device bounds a
universal counting function. A "no" in (iii) closes the question "does the 2026 diagonal
device reach NP" with a named reason. Never the converse of anything.
Needs. Sources in hand (three PDFs plus the Anthropic paper text). No compute, no build, no
new fetch. Expected outcome, stated now: (iii) "inherently counting" and (iv) "not
determined from the text"; that is, most likely a negative result with a precise reason.
### Candidate 2 (does not really qualify; listed because it is cheap and checkable): reproduce the kernel checks
Step. Build eth and vp-vnp in a sandbox, run the axiom print and the comparator.
What success would show. That the two Lean developments are accepted by the kernel on our
machine; it would turn "kernel check not reproduced by us" into "reproduced".
Direction. None toward NP. It concerns the status of two claims we do not use as premises.
Needs. The user's explicit yes (third-party code), a sandbox, about 8 minutes on 24 CPUs and
7 GB for eth by the README; network access for Mathlib's cache.
### Candidate 3 (does not qualify; listed to say why): thin interpolation, a lower bound for one family
Step. 348's item: a two-layer band for a family with dense negatives (complete
(k-1)-partite graphs against k-cliques), try to prove that its monotone size exceeds its
slices' by a growing factor.
Why it does not qualify. 348 and 358 found no approach; a proof is at least as hard as a
superlinear bound for an all-deletions problem; and by 369 even a full answer at D = 2 does
not move the curve. No checkable next step that I can name.

## What does not qualify at all
Meta-complexity (equivalences only); the decoder line (parked with reasons); the uniform
magnification hypothesis (needs an explicit hard problem for P-uniform circuits: the authors'
own open question; I tried to see a route through a universal language while writing this and
the generator-time exponent blocks it, as in the Santhanam-Williams proof); the algebraic
route (no implication from VP != VNP to a Boolean bound is known); Frege-type systems.

## Recommendation
Run Candidate 1 as 375 if a project is wanted: it is the one place where today's reading
produced a specific question whose answer changes a line of PATHFINDING (5a and section 1),
and it needs nothing but texts in hand. Its expected outcome is negative. If a negative
answer with a named reason is not worth a project, then nothing qualifies, and I would say
so plainly: after 365-374 I see no checkable step that moves any route toward NP.
Candidate 2 is worth the user's decision on its own grounds (it concerns how much weight
the two claims can bear), not as pathfinding.
