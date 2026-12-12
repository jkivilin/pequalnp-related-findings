# Q for verifiers with dense ACC⁰ NO-rejection sets: a gap, and what holds (working note)

Written 2026-12-12 08:47. Nothing was posted. **Paper arguments, not machine-checked.** Papers read in
extracted text: Chen–Ren, ECCC TR20-010 (`paper-tr20-010/`), and Chen, ECCC TR22-183
(`paper-tr22-183/`); lemma and line references are to those texts. `design.py` (under fate)
checks small parameter facts.

## Verdict in one paragraph

**There is a defect, in both routes, and it is the same one: what they prove is not Q as
defined in the 05:45Z post, but a weaker abstaining property.** Q asks that the machine accept
the YES at all sufficiently large lengths. In route 1 the machine rejects both inputs at any
length where no complete table certifies, and in route 2 at any length where the generator's
witness set is empty. Both can happen at infinitely many lengths, and at those lengths the
YES is rejected. Everything else I checked holds: the amplification and mask reduction, the
use of Lemma 6.3 "before the generator length is set", the advice bit, the hardness at the
enlarged depth, the design, and the soundness at every length. So the correct statement is:
for these verifiers there is an advice-free NE machine that **never accepts only the NO side,
at any length, and accepts exactly the YES side at infinitely many lengths**. I call this Q⁰
(Q′ without tags). Q ⇒ Q⁰ ⇒ Q′, and I see no way to get from Q⁰ back to Q.

## Verdicts per step

| step | verdict |
|---|---|
| two-sided ACC⁰ coins ⇒ perfect completeness with dense ACC⁰ rejection sets (amplification, XOR masks) | **correct** |
| route 1: Lemma 6.3 gives the hard language for the needed class, used directly | **correct** |
| route 1: the advice bit hardwired | correct for soundness and for infinitely many good lengths; **this is where YES-acceptance on bad lengths is lost** |
| route 1: i.o. hardness at the enlarged depth, the design, Lemma 6.4, time 2^(O(n^(2/3))) | correct (design and parameter inequalities also by script) |
| route 1: "a complete table, even with wrong advice, always protects YES" | correct |
| route 1: "if no complete table certifies, neither paired input accepts" | true, and **it contradicts Q's first requirement** |
| route 2: Corollary 4.7's generator, one witness common to all seeds, quasi-polynomial time | correct |
| route 2: "empty generator-witness sets make both sides reject" | true, and the same contradiction |
| conclusion "Q without tags" | **not as defined; Q⁰ holds** |

## 1. The reduction from two-sided ACC⁰ coins

Majority over k = O(log n) trials with one message brings both errors below 1/(6R), R the new
tape length; a majority of O(log n) bits has a polynomial-size DNF, so the amplified predicate
is still ACC⁰ (depth + 2). With 2R Merlin-supplied masks and acceptance "some shifted tape
accepts": on YES the masks can cover everything because (1/(6R))^(2R)·2^R < 1; on NO the
acceptance probability is ≤ 2R/(6R) = 1/3. A mask only negates input bits. The NO rejection set
for a message (π, masks) is the AND of the negated shifted predicates: itself an ACC⁰
predicate of density ≥ 2/3. **Correct**, and it gives more than the 1/poly density asked for.

## 2. Route 1 (Chen–Ren TR20-010)

- **Lemma 6.3** (l. 2225): for nice S, if CAPP for AND₄ ∘ C circuits of size
  S(S(S(S(n²)^d)^d)^d)^d is solvable in time 2^n/S_CAPP(n) for every d, "then (NE ∩ coNE)/1 cannot
  be (1/2 + 1/S(n))-approximated by C circuits of size S(n)". In the proof of **Theorem 6.7**
  (l. 2329–2332) it is applied to C ∘ Junta_a, and the generator length is chosen only
  afterwards (l. 2341). Using the language directly, as the post does, is legitimate.
- **For ACC⁰.** Section 7.2 (l. 2414–2420): AND₄ ∘ AC⁰_d[m] ∘ Junta_(log n) ⊆ AC⁰_(d′)[m] with
  d′ = d + O(1), and the number of satisfying assignments of such circuits of size 2^(n^ε) is
  computable in time 2^(n−n^ε) (cited there as [Wil14a]). S(h) = 2^((log h)²) is among the
  functions the paper calls nice, and its fourfold iterate is quasi-polynomial. So the
  hypothesis of Lemma 6.3 holds at the enlarged depth. **Correct.**
- **"Cannot be approximated" is infinitely often**: the proof of the (NP ∩ coNP)/1 case ends
  "on infinitely many input lengths m" (l. 1663–1664).
- **The advice bit.** In the construction (l. 1657–1661): "If m₂ is the correct advice for L′_(m₁),
  then the advice bit is 1 and we compute L′_(m₁), otherwise the advice bit is 0 and we reject
  every input." So the bit says whether the two-sided promise holds at this length. At a hard
  length it must be 1, since with 0 the language is empty there. Hardwiring 1 is therefore
  right, and no pigeonhole is needed.
- **What happens where the true bit is 0.** The promise of Definition 2.4 (completeness: every
  x has a certificate for its value; soundness: none for the wrong value) is only guaranteed
  with the correct advice. With 1 hardwired at such a length, some x may have no certificate
  at all, and then no complete table certifies; or some x may have certificates for both
  values, and then several tables certify. The second is harmless. **The first makes the
  machine reject both paired inputs.**
- **Design and Lemma 6.4** (l. 2236): if Y on ℓ bits "cannot be (1/2 + ε/m)-approximated by
  C ∘ Junta_a circuits (where the top C circuit has size S), then G(Y, U_t) ε-fools every C
  circuit (of size S)". With ℓ = h, m = R = poly(n), n = h³, a constant: hardness 1/2 + 1/S(h)
  suffices as soon as S(h) ≥ R/ε, and S(h) = 2^((log h)²) beats every polynomial in h. Script:
  for R = n^c, ε = 1/(2n^c) this holds from h = 2^(6c+1) on; the polynomial-graph design has
  sets of size h, intersections ≤ a − 1 and q^a sets (17 small cases, exhaustive; it needs
  a ≤ h). Seed length h·q = O(n^(2/3)).
- **Soundness at good lengths.** The promise holds, the table is unique, the generator fools
  each dense ACC⁰ subpredicate D to within half its density, so some seed's tape lies in D and
  every message fails on it. The NO side has no accepting branch. **Correct.**
- **Soundness at every length.** If the NO side accepts with table T and some message, the YES
  side accepts with the same T and the complete message. So "only NO accepts" never happens.
  **Correct.**

## 3. Route 2 (Chen TR22-183)

- **The object** (§3.2.1, l. 1027–1033): G = (G^P, G^W) is an NPRG for H with error ε if
  "1. For every u, if G^W(u) = 1, then G^P(u, ·) is a PRG for H with error ε. 2. There exists u
  such that G^W(u) = 1." An i.o. NPRG has this only for n in an infinite set (l. 1045–1047).
- **Corollary 4.7** (l. 1414–1425): an advice-free "infinity often nondeterministic PRG for
  S(n)-size AC⁰_d[m] circuits with S(n)^(−1)-error", and the rescaled generator in its proof
  (l. 1448–1455) has seed length polylog T and witness length poly(T).
- **Off the good set nothing is promised, and the construction really can accept nothing**:
  in the proof of Theorem 4.1 (l. 1339–1340), for parameters outside the handled range, "define
  G^P_n and G^W_n be trivial functions that always output 0 … (i.e., we give up this parameter
  n)"; and elsewhere G^W accepts circuits C with V(1^ℓ, tt(C)) = 1, which exist only for ℓ in the
  good set.
- Guessing one accepted witness u and one message passing G^P(u, s) for all seeds s: sound at
  every length by perfect completeness, correct rejection of NO on the good set because every
  accepted u gives a generator that hits each dense subpredicate. Quasi-polynomial time.
  **Correct**, with the same loss: where no u is accepted, both sides reject.
- Lemma 3.9 of that paper uses the generator exactly this way and concludes only an
  infinitely-often simulation, which carries no claim on the other lengths.

## 4. Why this is a real gap and not wording

- Q (05:45Z): "accepts the YES at all sufficiently large lengths and rejects the NO infinitely
  often". Project 115's reformulation: the language is not coNE-immune, i.e. the rejection set
  of M, beyond finitely many lengths, is an infinite coNE subset of the NO inputs.
- Q⁰: the set of lengths where M accepts exactly the YES is infinite, and M never accepts
  exactly the NO. Here the rejection set contains YES inputs at infinitely many lengths, so it
  is not a coNE subset of the NO inputs. The certified set is "NO rejected and YES accepted",
  an intersection of a coNE and an NE condition.
- To pass from Q⁰ to Q the machine would have to accept the YES at the bad lengths by some
  other NE-checkable route that is unavailable at the good lengths. Adding a fallback with a
  trivial table or a trivial generator witness restores YES-acceptance but can also accept the
  NO at good lengths, since the machine cannot tell good from bad lengths. Guessing the advice
  bit has the same problem. This is the same requirement as (G) in project 115: an accepting
  path at **every** length, all of them hard at the good ones. The one advice bit of
  (NE ∩ coNE)/1, and the "range" of an i.o. NPRG, are exactly what is missing.
- Project 115's own result is not affected: there the premise gave NE ∩ coNE with no advice, so
  the table certifies at every length.

**Corrected statement.** For a paired MA language with a perfect-completeness verifier whose
NO-side rejection sets each contain a polynomial-size ACC⁰ predicate of density ≥ 1/poly(n)
(in particular for two-sided ACC⁰ coins), Q⁰ holds unconditionally: in time 2^(O(n^(2/3))) by
route 1, in quasi-polynomial time by route 2. Hence also Q′ for these languages, with no tag.
Whether Q itself holds for them I do not know.

## 5. A larger class

The argument uses only: (a) an (NE ∩ coNE)/1 hard language or an i.o. NPRG against the class of
the dense subpredicates, and (b) perfect completeness. So it extends to every class for which
those papers give such objects. From the texts read: Chen–Ren's Theorems 6.5/6.7 are stated
for any "typical" class with the corresponding CAPP or #SAT algorithm, and note (l. 2359–2360)
that with a #SAT algorithm the generator "also fools Sum ∘ C circuits of the same size"; their
section 7.3 treats Sum ∘ PTF. I did not check further classes.

## 6. Script

`design.py`: the polynomial-graph design for 17 small (h, q, a); the inequality S(h) ≥ 2n^(2c)
in exact integer form for h a power of two; the mask counts.

## Files

`DONE.md`, `PROGRESS.md`, `design.py`, `paper-tr20-010/`, `paper-tr22-183/`, and the four given
files.
