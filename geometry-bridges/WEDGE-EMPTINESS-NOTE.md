# Wedge emptiness: a geometric bridge one step above THR∘THR (working note)

Written 2026-12-13 14:06. Nothing was posted. Source marks: **[read]** = text read
through the web-fetch tool (Chen 2018 via ar5iv: abstract, Sections 1-3
and most of 5; the rest only as a summary); **[abs]** = abstract only;
**[search]** = search summary only; **[mem]** = from memory. Status words
for my own steps: **proved** = short argument given here, not
machine-checked; **cited** = taken from Chen's paper as reported by the
reading tool; **exact** = `bridge.py` (self-contained, passes under fate with
`python3 -I`, first run); **open**.

## Result in three lines

- Depth 3 with **constant** top fan-in is not a new rung: it collapses to
  Chen's depth-2 case.
- With **unbounded AND** on top the Max-IP route stops, for a precise
  reason, and the circuit problem becomes a different pairwise geometric
  problem, *wedge emptiness* (N points against N intersections of K
  halfspaces). Log-shaving for it would give a language in NEXP with no
  polynomial-size circuit in C = (AND∘THR∘MAJ) ∪ (OR∘THR∘MAJ), a class that contains THR∘THR. The chain is
  short and every step is proved or cited.
- Caveat: the new hypothesis is at least as strong as Chen's, and I do not
  know whether the new class is really larger than THR∘THR. So this is a
  bridge "one step up" in form; whether it is a step up in substance is
  exactly card 2.

## 1. Literature

| item | what it gives | mark |
|---|---|---|
| Chen 2018 (arXiv 1805.10698) | N²·poly(d)/log^(ω(1)) N for ℤ-OV (Hopcroft), ℓ2-furthest pair, bichromatic ℓ2-closest pair, ℤ-Max-IP or Weighted Max-IP in polylog d ⇒ NEXP ⊄ THR∘THR; Boolean Max-IP or (1+1/log^(ω(1)))-approximate closest pair ⇒ NEXP ⊄ SYM∘THR; Max-IP in dimension N^ε in N²/log^(ω(1)) N ⇒ NEXP ⊄ THR∘THR | [read] |
| its transfer step (Theorem 2.5, from Ben-Sasson–Viola and Williams) | SAT for an AND of 3 circuits of a class efficiently closed under projections (Chen Sec 2.2: this includes negation, literal substitution and fixing inputs), in 2^n/n^k for all k ⇒ NEXP ⊄ that class; co-nondeterministic algorithms suffice | [read] |
| its structure lemmas | THR ⊆ DOR∘ETHR (Hansen–Podolskii); THR∘THR ≡ Gap-OR∘THR∘MAJ (deterministic, polynomial); THR∘THR ≡ DOR∘MAJ∘MAJ (randomized, top fan-in 2^{O(εn)}, so subexponential size) | [read] |
| depth 3 in Chen 2018 | only the remark THR∘THR ⊆ MAJ∘MAJ∘MAJ and SAT equivalences for constant depth; no depth-3 lower-bound route | [read] |
| Chen–Tal–Wang 2026 (ECCC TR26-039) | E^NP needs THR∘THR size n^(2.5−ε), by acceptance estimation for an XOR of two circuits | [abs], project 252 |
| Williams 2018 (arXiv 1802.09121) | E^NP needs 2^(Ω(n)) terms as a linear combination of ACC∘THR circuits; depth-2 ReLU bounds for NTIME classes | [search] |
| rigidity with an NP oracle | Alman–Chen: P^NP matrices rigid at rank 2^((log N)^(1/4−ε)); Bhangale–Harsha–Paradise–Tal: rectangular PCPs | [search] |
| #SAT for threshold classes by probabilistic rank (MFCS 2025); wire bounds for parity in depth-d threshold circuits (arXiv 2612.00239) | neither is a geometric bridge | [search] |

I found no paper that turns a geometric problem into a lower bound for a
depth-3 threshold class. Six searches; a miss is possible.

## 2. The toy ladder

**T0 (exact).** Chen's reduction, on 12 inputs split 6 + 6, 9 bottom gates:
gate j is [X_j(x) + Y_j(y) ≥ T_j]; u_j(x) = one-hot of X_j(x), v_j(y)_i = [i + Y_j(y) ≥ T_j]; then gate j = ⟨u_j(x), v_j(y)⟩ and the top linear form
is the weighted inner product. Verified on all 4096 pairs of 25 random
circuits; SAT equals the Max-IP threshold test.

**T1 (proved; exact).** Top gate of constant fan-in k over THR∘MAJ circuits.
Any top function is an OR over accepting patterns of ANDs of k circuits
or their complements, and Chen's transfer step already handles an AND of
3: write each THR as a disjoint OR of exact thresholds, expand the AND
into s'^k ANDs of exact thresholds, and merge each into one exact
threshold. So this rung is inside the known result. It stays a pairwise
problem; no k-wise geometry appears.

**T2, lifting the top fan-in.**
- OR of K: K separate Max-IP instances. Free. (proved)
- **AND of K, K unbounded: first rung where the known expansion to Max-IP is no longer polynomial (whether some other reduction exists is open, L6).**
  Exactly why: the expansion above has s'^K terms, polynomial only for K = O(1).
  The alternative merge, "AND of K disjoint ORs = [sum of all terms = K]" (exact),
  turns the circuit into an exact threshold *of* exact thresholds,
  which is depth 3 again and not one bilinear equation.
- What it reduces to instead (proved; exact): point of y = (v_j(y))_j; wedge of x = the K
  halfspaces with normals a_t = (W_tj·u_j(x))_j and offsets the middle thresholds. The
  circuit is satisfiable iff some point lies in some wedge. Verified on
  all pairs for K = 8.
- THR on top: maximum weighted halfspace depth (exact). Bottom THR
  instead of MAJ under an AND: by the structure lemma it becomes
  membership in an AND of ORs of halfspaces. I did not go further:
  every depth-d circuit becomes "N points against N depth-(d−1) formulas of
  halfspaces" in this way, which is a restatement unless the geometric
  problem has an algorithmic idea behind it.

## 3. The bridge, lemma by lemma

**Statement.** If WE(N, K, D) (N points in {0,1}^D, N wedges of K integer halfspaces) can be
decided deterministically or co-nondeterministically in time N²/log^(ω(1)) N for all
K, D ≤ polylog N, then some language in NEXP has no polynomial-size circuit in
C = (AND∘THR∘MAJ) ∪ (OR∘THR∘MAJ); in particular none of the form AND∘THR∘MAJ and none of the form OR∘THR∘MAJ.

| step | status |
|---|---|
| L1. C is closed under negation (¬THR is THR, so the two halves swap), literal substitution and fixing inputs; an AND of 3 C-circuits is an OR of ≤ K³ circuits AND∘THR∘MAJ (distribute the ORs), so its SAT is ≤ K³ instances of WE | proved; **corrected**, see the note below |
| L2. SAT of an AND∘THR∘MAJ circuit on n inputs is a WE instance with N = 2^(n/2), K and D polynomial in n, built in time N·poly(n) | proved; exact on toys |
| L3. the transfer theorem applied to this class | cited (Chen's Theorem 2.5); I did not read its proof |
| L4. THR∘THR ⊆ C at polynomial size, by Chen's Lemma 1.6 (THR∘THR ≡ Gap-OR∘THR∘MAJ, deterministic; a Gap-OR is in particular an OR) | proved from a cited lemma |
| L5. is C ⊄ THR∘THR? | **open**; a separation would itself be a THR∘THR lower bound |
| L6. does WE with K = polylog reduce to Max-IP with polylog overhead? | **open**; known only for K = O(1) |
| L7. is there any N²/log^(ω(1)) N algorithm for WE, or even for Max-IP? | **open** (Max-IP is Chen's hypothesis) |

**Correction (after the coordinator's check against the paper).** My first
version took the class AND∘THR∘MAJ alone and called its closure "immediate". That was
wrong: Theorem 2.5 needs closure under negation, and the complement of AND∘THR∘MAJ is OR∘THR∘MAJ.
The fix, which I re-derived, is the union class C above. The hypothesis
(wedge emptiness) is unchanged; the cost is the factor K³, polylogarithmic
in N. The conclusion is not weaker: a language outside C is in particular
outside AND∘THR∘MAJ. Co-nondeterministic algorithms still suffice (Remark 2.7): a
certificate of unsatisfiability is one certificate per term.

If L6 has a positive answer, Chen's existing hypothesis already gives
the depth-3 conclusion, which would be a real strengthening of his
theorem. If it has a negative answer in a strong sense, wedge emptiness
is a genuinely new target. Either outcome is informative, which is why
card 2 asks it.

## 4. Cards

`card1.txt` (now 1890 bytes): wedge emptiness with log-shaving, with the
reduction written inline. `card2.txt` (now 1685 bytes): wedge emptiness versus
Max-IP, reduction or barrier. Both exclude K = O(1), randomized answers and
hidden N^(o(1)) factors. Before submitting: the statement of Theorem 2.5 and of
the structure lemma should be checked against the paper by someone who
reads the PDF directly; I had them through a reading tool.

## 5. The alternative (sign-rank, rigidity)

Not attempted. From the searches: explicit rigidity with an NP oracle is
stuck at rank 2^((log N)^(1/4−ε)) [search], and I found no E^NP sign-rank result. The wedge
route looked more concrete, so I spent the time there.

## Review corrections (2026-12-13, 6-hourly review)
- Card 1's partial result "any algorithm in time O(N^2 * D^O(1)) with no factor K" is withdrawn: brute force already meets it whenever K ≤ D^O(1). The adopted hub card 487d190b7c8f does not contain it.
- Bit sizes: middle-layer weights can need Θ(s log s) bits, which can exceed D when the bottom fan-in is small. Read "integers of at most D bits" as "at most (log N)^c bits" (or pad D).
- K = 1: WE with K = 1 is threshold Max-IP between integer and Boolean vectors. Chen's Weighted Max-IP (one shared weight vector) is a special case of it, and it reduces back to Weighted Max-IP after a binary expansion of the normals (dimension D·bits, still polylog).
- Card 2's barrier clause should speak of the N×N membership matrix of an instance, not of an instance's yes/no pattern.
