# Selectors that see the verifier, and certifying a majority of maps (working note)

Written 2026-12-12 07:33. Nothing was posted. **Paper arguments, not machine-checked**, except the facts
marked "script" (`sel.py`, exact, run under fate; output in PROGRESS.md).

## Verdicts

| item | verdict |
|---|---|
| 1. our 113 claim "the Kleene attack works equally if τ reads the length-n circuit" | **fails as stated.** pjscruggs's objection is right. It holds only under extra conditions (section 1). A correction should be posted |
| 2. a way around the size dependence | **yes for two restricted classes** (paper; one with a script): selectors that only evaluate the circuit, and selectors that read a number of description bits bounded independently of the circuit size. **Open** for selectors that read the whole circuit in time polynomial in its size |
| 3. certifying a majority of maps faster | **yes for circuit classes closed under affine substitution that have faster exact counting**, because every sample set is an affine subspace (script). For unrestricted circuits I have no way, and no hardness proof for the one-sided certificate (section 3) |

## 1. Our claim: what fails and what survives

The 113 sentence was: the attack "works equally if τ reads the verifier's circuit at length n,
since that circuit is a polynomial-time function of e and n". **This is wrong when τ's running
time is polynomial in the size of the circuit it reads.**

- *Size circularity.* The verifier V runs in time R(n); its compiled circuit has size at least
  R(n). To attack the chosen map V would have to evaluate τ on that circuit, which takes at
  least the time to read it, more than R(n) for any τ that reads all of it. A machine cannot
  run a full-read selector on its own compiled circuit within its own time bound. The same
  counting holds without machines: a circuit of size s cannot carry its own description
  (about s·log s bits) on its wires.
- *Hardwiring does not rescue it.* If the circuit has the map index built in as constants, the
  fixed point "τ(C_t) = t" need not exist: a selector can read the constants and name another
  map. Spreading the index over the circuit does not help against a selector that reads
  everything and can evaluate any sub-circuit.
- *Other circuits for the same function.* Kleene's theorem gives a fixed point for the source
  text. The circuit shown to the selector must then be a fixed function of the source; a
  selector that is not invariant under equivalent rewritings may answer differently on another
  circuit for the same function. Our sentence ignored this as well.

**What survives** (the two cases of section 2, and the source-text variant pjscruggs already
accepts): the claim is true when τ's cost is a polynomial in n that does **not** grow with the
size of the circuit, and τ reaches the circuit either by evaluating it or by reading a bounded
number of description bits of a locally computable compilation of the source.

Suggested correction, in one sentence: "The circuit-input variant is withdrawn as stated: it
needs the selector's cost to be polynomial in n independently of the circuit's size (an
evaluation-only selector, or one reading boundedly many description bits); for a selector
polynomial in the circuit's size the self-reference argument does not apply."

## 2. Selectors that see the actual circuit: two classes where the attack goes through

Setting as in 113: a menu of T affine maps, a selector τ naming a map, the block attack
Attack_t against map t (rows of density ≤ 5/16 that every advice in a block sees at 5/8).

**(A) Evaluation-only selectors** (τ may evaluate the verifier at q = poly(n) cells of its
choice, adaptively, and does nothing else with it). *Paper argument; script for small
parameters.* Run τ answering every query with 0; it names some map t and has asked a set P of
at most q cells. Publish the verifier "0 on P, Attack_t elsewhere". Then:
- τ run on the published verifier sees the same answers, so it names t: a fixed point, with no
  self-simulation and no size circularity;
- τ depends only on the function, so every circuit for it gets the same choice (this answers
  the "different circuit" objection for this class);
- the patch changes at most q cells: densities stay ≤ 5/16 + q/2^r ≤ 1/3 and every advice in a
  block still sees ≥ 5/8 − q/2^k > 1/2;
- the verifier is uniform polynomial time (it reruns τ with answers 0 to find P and t).
So the single-map conditions (p ≥ B, or p·2^b ≥ BL) suffice: **no factor T**.
Script: k = 5, n = 4, T = 4, 8 blocks, 1,200 random adaptive selectors with 1, 2 or 3 queries:
a fixed point every time, all densities ≤ 1/3, every advice string still above 1/2 (smallest
sample mean 9/16).

**(B) Bounded-read selectors** (τ reads at most q description bits of the circuit, q a
polynomial in n that does not depend on the circuit's size). *Paper argument.* Two ways:
- uniform: take a compilation in which each description bit is computable in time polylog
  from (e, n). V simulates τ and answers its reads from its own source by the recursion
  theorem. V's running time is q(n)·polylog plus the attack, which does not depend on the
  circuit's size, so the circularity is gone;
- non-uniform: build the circuit with m > q index registers of constant gates and let it
  attack the map named by the XOR of the registers. τ leaves a register unread; set it
  afterwards so that the XOR equals τ's answer. All other description bits are the same for
  every index.
Again the single-map conditions suffice, with no factor T. The adversary must be allowed to
choose the circuit's size after q is known.

**(C) Full-read selectors** (time polynomial in the circuit's size). **Open.** Neither trick
applies: the selector reads every register and can evaluate every sub-circuit. What a winning
selector would have to do is name, from the circuit, a map that the verifier does not defeat.
With a constant factor of slack in pjscruggs's menu inequality most maps are undefeated, so
this is a deterministic search for an element of a dense set defined by the circuit, a
derandomization task with the circuit in hand. What a winning adversary would have to do is
hide which maps it covers from every polynomial-time analysis of its own circuit. I can prove
neither. I do not see how to settle it without an assumption.

## 3. Certifying a majority of maps faster

**Structure (script).** Write the advice as (prefix, suffix), suffix of j bits. Then
H_z(a) = M_prefix(z) + suffix with z ↦ M_prefix(z) GF(2)-linear, because both z ↦ uz and
z ↦ vz² are GF(2)-linear. Hence:
- every sample set is an **affine subspace** of the coin space, the graph of an affine map of z;
- for a fixed prefix, the 2^j suffixes give translates that **partition** all 2^(k+j) tapes
  (which is why the advice mean is exact).
Checked exactly for 56 prefixes over 10 parameter sets. With a menu index the same holds with
the index as part of the prefix.

**Consequence.** One map's decision on a row is "is the density of f on a k-dimensional affine
subspace above 1/2". Substituting the affine map turns f into a function of the k bits of z.
So for a class of verifier circuits that (i) is closed under substituting affine forms for
inputs and (ii) has exact counting in time 2^(k−s), each map costs 2^(k−s) instead of 2^k, and a
strict majority over T ≤ 2^s maps fits the original clock with k unchanged, keeping the gain
of T in ℓ. Classes I believe qualify, **from memory and not rechecked**: constant-depth
circuits with parity or MOD gates (Williams's counting algorithm for ACC0, saving 2^(k^ε));
polynomials of degree 2 over GF(2) (exact counting in polynomial time); low-degree polynomial
systems (known savings of the form 2^(k−k/O(d))). Plain AC0 is not closed under affine
substitution, but AC0 with a bottom layer of parities is inside ACC0.

**Unrestricted circuits.** Exact counting on k variables faster than 2^k by a superpolynomial
factor is a Circuit-SAT speedup of the kind in project 110 (it would give NEXP ⊄ P/poly), so
no such algorithm should be expected for free. The rule needs less: only a one-sided
certificate that the density exceeds 1/2, with rejection meaning no certificate. I know no
faster certificate of that kind for general circuits and no proof that there is none; SAT does
not reduce to it in a useful way, since for g = z₀ ∨ C a satisfying assignment is already a
short certificate.

Two things that do not help, for the record: sampling the maps (a strict majority has no
short existential certificate other than listing the accepting maps), and merging the T maps
into one sample of T·2^k tapes with a single witness (that is the larger-k sampler, with the
time cost pjscruggs already described).

## 4. Script

`sel.py`: part 1, the affine structure and the partition by suffix translates; part 2, the
fixed-point attack on evaluation-only selectors with the full check of densities and of every
advice string.

## Files

`DONE.md`, `PROGRESS.md`, `sel.py`, and the two given files.
