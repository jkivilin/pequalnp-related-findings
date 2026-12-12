# A range-avoidance formulation of the translated sample (working note)

Written 2026-12-12 09:50. Nothing was posted. Status words: **proved** = short self-contained argument
(paper, not machine-checked; exhaustive small check where marked, `decoder.py`); **paper** =
relies on earlier notes or cited results; **unsure** = not settled. Results on range avoidance
are quoted from memory or from one search result and marked so; no paper was downloaded.

## Verdicts

| item | verdict |
|---|---|
| every bad table is decoded | **proved**; exhaustive on five small parameter sets |
| every non-failure output is bad | **proved**; same check |
| the length count q(r − 1) + ⌊q/3⌋ + poly(n) < qr | proved (needs only poly(n) + ⌊q/3⌋ < q) |
| avoidance ⇒ NEXP ⊄ P/poly | **paper**, correct; the property obtained is **Q′ with n-bit tags** |
| NEXP ⊄ P/poly ⇒ avoidance | **paper**, correct; the generator sizing fits |
| so: (for every c the tagged avoidance statement) ⟺ NEXP ⊄ P/poly | correct |
| (b) does the orbit structure make avoidance easier than general non-image? | **no** (proved): deterministic avoidance of this map gives explicit hitting sets for general circuits; the hardness sits entirely in the header's circuit class |

## 1. The decoder

Image of the decoder = {bad tables} ∪ {all-zero table}.
- *Bad ⇒ decoded.* Given a bad H with (f, a): f(h_i) = 0 for all i, and f(h_i ⊕ a) = 1 for at least
  2q/3 of the i, hence for at least ⌈2q/3⌉. Take as representative the endpoint of {h_i, h_i ⊕ a}
  with pivot bit 0. Where the partner has value 1 the position is mixed and the decoder
  returns h_i. The other positions number at most ⌊q/3⌋ and each gets an orientation bit,
  consumed in order; unused bits are arbitrary.
- *Non-failure ⇒ bad.* Every output entry has f = 0, and the mixed positions, at least
  q − ⌊q/3⌋ ≥ 2q/3 of them, have f = 1 at the partner.
- Details asked about: a ≠ 0 is needed (else x and x ⊕ a coincide) and is in the header; the
  pivot convention only fixes which endpoint names the pair; a table is an ordered list, so
  repeated tapes and repeated pairs are handled position by position; several different
  orbits cause nothing special. Underflow means more double-zero positions than orientation
  bits and is a failure. The all-zero table is in the image whether or not it is bad.
Script: for (r, q) ∈ {(2,2), (2,3), (2,4), (3,2), (3,3)}, all functions f, all a ≠ 0, all inputs:
the image equals the bad tables plus the failure table. (With all functions allowed and such
small q most tables are bad; the check is of the decoder, not of the count.)

## 2. The equivalence

A non-image is a table H ≠ 0 such that no circuit f of size ≤ n^c vanishes on H while having
average ≥ 2/3 on a translate: condition (C) of project 122 with threshold 2/3.

**Avoidance ⇒ NEXP ⊄ P/poly (paper).**
- A non-image hits every circuit of size ≤ n^c with density ≥ 2/3: if f vanished on H, some
  translate would have average ≥ 2/3 by averaging, and that translate is by a ≠ 0 because the
  average on H itself is 0.
- For a paired MA language with a perfect-completeness verifier whose rejection rows are
  circuits of size ≤ n^c on r ≤ n^c coins: with tag u, guess an accepting output H of the
  transducer and a message passing all of H. If the output set is empty both sides reject;
  otherwise the YES is accepted; whenever the NO is accepted so is the YES (same H, perfect
  message). For the good tag every output hits every NO row, so the NO is rejected.
- This is exactly **Q′ with tags of at most n bits**: every tag sound at every length, some tag
  predicting infinitely often. It is not Q or Q⁰, because of the tag. Q′ for all paired MA
  languages gives NEXP ⊄ P/poly (projects 115, 116). The transducer for c covers the languages
  whose verifiers fit n^c, hence "for every c".

**NEXP ⊄ P/poly ⇒ avoidance (paper).** As in projects 115/116: either EXP ⊄ P/poly and the
exact table of a hard language is used with an idle tag, or NEXP ≠ EXP and the tag is an
instance x all of whose witnesses y are hard, infinitely often; the transducer guesses y and
outputs the list of G_y(s) over all seeds, repeated to length q.
- Sizing (IKW Theorem 11): output length and fooled size m′ ≥ n^c + O(r), say n^(c+1); seeds of
  m′^ε bits with ε < 1/(c + 1), so the list has at most 2^n entries; both are powers of two, so
  repetition to q = 2^n keeps every average exactly. The tag x has m′^δ ≪ n bits.
- A shifted circuit f(· ⊕ a) has size ≤ n^c + O(r) and is fooled too, so the averages on H and
  on H ⊕ a both lie within ε of the true density: a swing from 0 to 2/3 needs 2ε ≥ 2/3. With
  ε = 1/m′ this is excluded.
- H ≠ 0: the tester "first coordinate" has average within ε of 1/2.
- Tags without a witness have an empty output set; no promise is needed for them.
Both directions are correct, so the conjectured equivalence holds.

## 3. (b) Does the orbit structure help?

**What the map is** (proved). Ignoring the orientation counter and the failure flag, the
decoder is a product map with a shared header: each output block is g_(f,a)(x), "the endpoint
of {x, x ⊕ a} where f is 0", and the image of g_(f,a) is {y : f(y) = 0, f(y ⊕ a) = 1}, of density
at most 1/2. A table avoids the decoder iff for **every** header its entries are not (up to
the ⌊q/3⌋ slack) all inside that header's image. This is the classical problem of one set of q
points meeting the complement of each of 2^(poly(n)) sets given by small circuits: a hitting
set.

**Consequence** (proved, by the averaging step above). Any procedure that outputs a non-image
outputs a hitting set of size 2^n for all circuits of size ≤ n^c and density ≥ 2/3 on n^c bits.
- Deterministic 2^(O(n))-time avoidance for every c would give explicit hitting sets for
  general circuits, and from them a function in E that needs circuits of size about n^c for
  each c (the standard prefix argument; whether this is implied by known results I am
  **unsure**, I believe it is open).
- With an NE transducer and n-bit tags it is exactly NEXP ⊄ P/poly (section 2).
So the two-evaluation structure does not make avoidance easier: each block evaluates an
arbitrary small circuit, and the difficulty is the class of headers, not the shape of the map.

**Restricting the header class is where things become easy.** If f ranges over a shift-closed
class with an explicit generator of error below 1/3, the generator's list is a non-image
(project 122). So the map with AC⁰ headers is avoided in quasi-polynomial time (Braverman),
with ACC⁰ headers by Chen's generator witnesses at its good lengths, and so on.

**Comparison with known results on range avoidance** (from memory and one search result; not
rechecked against the papers):
- Korten: finding non-images of a general stretching circuit captures explicit constructions
  such as hard truth tables; a deterministic algorithm with an NP oracle is tied to circuit
  lower bounds for E^NP.
- Chen–Hirahara–Ren and Li: a single-valued FS₂P algorithm for general range avoidance.
  Applied to this map it gives a non-image in S₂E-type time unconditionally. That yields a
  predictor with a ZPP^NP-type oracle, which is already known since MA ⊆ S₂P; it does not give
  an NE transducer.
- Ren–Santhanam–Wang: explicit constructions (rigid matrices, hard functions) reduce to range
  avoidance for NC⁰₄ maps. Guruswami–Lyu–Wang (abstract, via search): range avoidance for
  NC⁰₂ is in polynomial time, and under a condition on correlation with low-degree parities
  "any almost pairwise independent set has some string that avoids the range of every circuit
  in the class", giving hitting sets for NC⁰, small-width CNF/DNF and De Morgan formulas.
- These locality results do not apply here: an output bit of the decoder depends on the
  whole header, on r − 1 input bits, on the value of an arbitrary size-n^c circuit at two
  points, on the counter of earlier double zeros and on the global failure flag. The stretch
  is also small: about 2q/3 bits out of qr.
- The Guruswami–Lyu–Wang phenomenon is the same as in project 122: for weak header classes a
  pseudorandom set contains (or is) a non-image.

## 4. Script

`decoder.py`: exhaustive comparison of the decoder's image with the set of bad tables, all
functions f as headers, for five small (r, q).

## Files

`DONE.md`, `PROGRESS.md`, `decoder.py`, and the given files.
