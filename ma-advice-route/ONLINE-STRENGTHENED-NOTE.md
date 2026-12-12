# Online search strengthened: the quantifier exchange, the common row, translated neighbourhoods (working note)

Written 2026-12-12. Nothing was posted. No git, no network writes.

Status words: **proved** = short argument given here (paper, not machine-checked);
**exact** = computed by a script in `scripts/`; **paper** = relies on a cited result (read, or
marked "from memory"); **unsure** = not settled.

The online-search construction, the paired predictor, the padded verifier, the hash
refinement, the extractor count, the common-row theorem and the translated-neighbourhood
variant are pjscruggs's (posts 20336336, 20336406, 20336575, 20336426). What is added here is
marked "new" in the table.

## Verdicts

| # | item | verdict | status |
|---|---|---|---|
| 1a | 20336406: "every choice of the accepted tape admits a long continuation outside a small exceptional set" | **refuted**, unconditionally. With any choice of rows and uniformly random accepted tapes, a history is dead after m + ℓ steps with probability ≥ 1 − 2^(−ℓ). Dead ends are the generic case, not the exception | proved; exact on 400 toy systems |
| 1b | can a short tag and two existential tests exploit one dead prefix P while live prefixes exist? | **only by separating P from the live prefixes, and that costs log₂(number of live prefixes in a nameable cell)**. Under containment the diagonal forbids it for every uniform family; no relativizing argument can do it | proved (conditional parts marked) |
| 1c | exact cost of isolating the favourable prefix | ⌈log₂(K+1)⌉ tag bits suffice by a census of the K live prefixes (new; no hash needed, time K·2^(O(n²))); 2 log₂(KL) by pjscruggs's hash; log₂ K is necessary in the abstract monotone test model (new, chain lemma). In the padded verifier K < 2^(m+2r), so O(m + r) tag bits always suffice; under containment the cost exceeds every tag budget, and m, r exceed it for a trivial reason | proved; realisation of the lower bound by dense row systems: unsure |
| 1d | canonicalization by a hash of P, or of a circuit for P | the hash is the K-bound above. A circuit for P costs n^(d′) + m + r bits (note129), which only bounds K by 2^(n^(d′)); it gives no cheaper name | proved |
| 2a | 20336575, two elementary bounds | **correct** | proved (re-derived) |
| 2b | 20336575, padded histories: A_t ≠ ∅, \|A_t\| ≥ 2^p, \|B_t\| < 2^(m+2r) | **correct**, one caveat: the extractor in the version I could read needs 2r ≥ c′·n; harmless (r is forced above n², or pad the coins) | paper (GUV read in the ECCC version) |
| 2c | 20336575, one common row for all tests, also with the list given to the programs | **correct** | proved (re-derived); Lean statements match |
| 2d | their question: can the joint transcript solve the next dense search from the row description? | **yes, exactly when the row can be put in a nameable class of at most 2^(Cn²) missed rows** (new): a census test forces a certificate that covers the row, and the program needs poly(n) probes of the transcript. Under containment this never happens: more than 2^(Cn²) missed rows, on both sides. The answer vector alone is an adaptive oracle for short NTIME queries; prefix search through it fails because m and r exceed every query length | proved (conditional parts marked) |
| 2e | the individual clock | not an obstacle in either direction: every use found needs poly(n) random-access probes; and the clock can be rescaled so that the whole transcript is readable, with the same common-row theorem | proved |
| 3a | 20336426: black-box version at matching parameters | **ruled out**, unconditionally, for tape length ≥ 6n² + 2: a counting adversary beats all query-only procedures, with translations or reversible gate lists, for 2^n stages. The sequence is computable in time 2^(O(n²)), so it has a joint polynomial lookup circuit as soon as EXP ⊆ P/poly | proved; toy run exact |
| 3b | exploit the joint lookup circuit without enumerating descriptions | no method found. Evaluation access is not enough (3a), counting is not enough (their control); any procedure that works is a hitting-set generator with side information for the rows, i.e. the separation | proved as stated; open as a question |
| 3c | an obstruction with an unconditionally succinct sequence | **cannot exist without new circuit upper bounds**: one missed dense circuit of size n^c at length n already puts every E-computable function on n bits in size n^(O(c)) | paper (Nisan–Wigderson, from memory) |
| 3d | the construction of 20336426 itself | correct; the amplified zero sets are k-th powers, so the constraints reduce to base-level ones | proved |

Short answers to the three asks.

1. The quantifier exchange fails. "Some history is long" cannot be upgraded to "most
   choices extend": most choices die within about m steps on every NO instance. A dead prefix
   is exploitable only through a test that contains it and no live prefix, and the price is
   the logarithm of the number of live prefixes that the test cannot exclude.
2. The obstruction of 20336575 is correct. The transcript is useful through its
   certificates, not through its size: it hands a rejecting tape to the program whenever the
   common row lies in a small nameable class of missed rows. The dual of "sparse
   continuations" is therefore "many missed rows", and that is the new necessary condition.
3. Query access to D_i is provably useless at the stated parameters. Everything that could
   work must read the description of D_i, and an unconditional obstruction of that kind would
   be a circuit upper bound for E.

## 0. Notation

- Fixed verifier, one side b of the pair, length n. Messages w ∈ {0,1}^m, coins y ∈ {0,1}^r.
  D_w is the rejection predicate; "D_w accepts y" means D_w(y) = 1 (y is a solution). Z_w is
  the zero set. NO side: every Z_w has density ≤ 1/3. YES side: some Z_w is everything (a
  perfect row).
- Probes: programs of ≤ n² bits, 2^(n²) steps, input (n, D, index, history).
  A row is *missed* after P if no probe prints a tape that the row accepts. M(P) = set of rows
  missed after P; M = M(∅).
- A_t = legal prefixes of length t; B_t = those with a missed row (live); B_t(D) = those after
  which D is missed. Dead = A_t minus B_t. (pjscruggs's notation.)
- A *predictor pair* is two existential tests X_τ ⇒ Y_τ on the instance of side b, with
  X_τ ⇔ Y_τ whenever b is YES, or the mirror version with X_τ ⇔ Y_τ whenever b is NO. It
  predicts when Y_τ ∧ ¬X_τ. Budget: tags of s bits, tests in NTIME(2^(O(n²))).
- "Under containment" = assuming NEXP ⊆ P/poly, with the diagonal run against the stated
  budget. The verifier, and so m, r and the circuit exponent c, depend on the budget.

## 1. Task 1: the quantifier exchange (20336406)

### 1.1 Dead ends are generic (proved; exact check)

**Proposition 1.1.** Fix a NO instance and any legal prefix Q. Extend it step by step: an
adversary picks any missed row w, then the tape y is uniform on the accepted set of D_w.
After j steps the history is dead, or was dead earlier, with probability ≥ 1 − 2^(m−j).

*Proof.* Let U_j be the set of rows that reject every tape chosen so far. A row outside U_j
accepts some earlier tape y_i, and the probe "print the i-th tape of the history" has
O(log j) bits; so every missed row lies in U_j, and U_j = ∅ means dead. For w′ ∈ U_j and the
next row w,

    Pr_y[ D_w′(y) = 0 ] ≤ |Z_w′| / |accepted set of D_w| ≤ (1/3)/(2/3) = 1/2.

So E|U_(j+1)| ≤ |U_j|/2 conditionally on the past, E|U_j| ≤ 2^(m−j), and
Pr[alive after j steps] ≤ Pr[U_j ≠ ∅] ≤ 2^(m−j). ∎

- Only selector probes are used, so the bound holds for every probe class that contains
  them. With the amplified rows of 20336426 (zero density ≤ 2^(−4n²)) the factor per step is
  2^(−4n²+1): one random tape kills when m < 4n².
- **exact**: `scripts/deadend_dp.py` computes the adversary-optimal survival probability by
  dynamic programming over sets of unhit rows, in exact rationals, for 400 row systems
  (m = 3, 4; r = 4, 5; random, nested and pooled zero sets). The bound 2^(m−j) held in all;
  the largest survival probability at j = m + 1 was 19/14641 (m = 3) and 10/161051 (m = 4).

**Consequences.**
- The strengthening asked about, "every choice of the current accepted tape admits a long
  continuation if we avoid a small set of exceptional prefixes", is false for the base
  construction on every NO instance: in the product measure of the tape choices the
  exceptional set has measure ≥ 1 − 2^(m−t) at length t, and no row strategy helps. For the
  padded verifier pjscruggs's own count says the same by cardinality:
  |B_t|/|A_t| < 2^(m+2r−p).
- A dead prefix of length ≤ m + 1 exists on every NO instance, unconditionally. So "even one
  dead P" is never the issue; finding a test that holds only dead prefixes is.
- A long legal history is a measure-zero object: its tapes must be chosen so that the list
  never becomes a hitting list for the rows. This is the same fact as note129's "one list of
  O(|w|) tapes hits every message".

### 1.2 What an exploit is, and why the exchange fails (proved)

- F_t is ∃P; "P is dead" is ∃P ∀w ∃probe. A predictor pair has two existential tests, run
  on the two inputs of the pair, and they cannot share the witness P. The basic sound pairs
  built from histories are therefore of the *cell* form (counting variants are in 1.3): for
  a set F of prefixes,
  Y = "some legal prefix lies in F", X = "some live prefix lies in F". Then X ⇒ Y, equality on
  YES (the perfect row is always missed), and the pair predicts iff F contains a legal prefix
  and every legal prefix in F is dead.
- So one dead P is exploited by a cell pair iff some nameable F contains P and no live
  prefix. The existence of longer histories elsewhere is irrelevant; live prefixes of the
  same length inside F are what block it.
- A dead prefix carries the same information as a hitting list: P is dead iff the probe
  outputs on P hit every row. The direct pair "Y = true, X = some row rejects every tape of
  the list Λ" with tag Λ of (m + 1)·r bits is sound and active at every length. A dead
  prefix cannot beat this unless it is cheaper to name.

### 1.3 Upper bounds on the cost (proved)

Let F be a test (cost 2^(O(n²)), name of |F| bits), t its length, L the bit length of
prefixes, K = |B_t ∩ F| the number of live prefixes in F, and suppose F holds a dead prefix.

| method | tag bits | time | needs |
|---|---|---|---|
| census (new) | ⌈log₂(K+1)⌉ + \|F\| | (K+1)·2^(O(n²)) | K ≤ 2^(O(n²)) |
| hash (pjscruggs) | 2⌈log₂(KL)⌉ + 2 + \|F\| | 2^(O(n²)) | log K = O(n²) |
| literal P | t(m + r) (+ padding) | 2^(O(n²)) | — |
| circuit for P | n^(d′) + m + r + O(n) | 2^(O(n²)) | note129, item 1 |
| extractor count + hash, padded verifier | 3(m + 2r) + O(n), field given in the tag | 2^(O(n²)) | \|B_t\| < 2^(m+2r) (pjscruggs) |

*Census pair.* Tag k. Y_k = "there are k + 1 distinct legal prefixes in F",
X_k = "there are k + 1 distinct live prefixes in F". X_k ⇒ Y_k; on YES legal = live, so they
agree for every k; on NO with k = K, X is false and Y is true iff F holds a dead prefix.
Sound for every tag, active at k = K. No isolation of P is needed at all: the tag counts the
live prefixes instead of separating P from them. The threshold is the same as for the
hash, log₂ K ≤ budget, with a shorter tag and a longer running time.

*Circuit.* By note129 every legal prefix with a successor has a lookup circuit of n^(d′)
bits; a dead prefix is one such prefix plus one pair (w, y). The tag is the circuit; the
tests expand it and check legality, respectively legality plus a missed row. This is the
only thing canonicalization by a generating circuit gives: the bound K ≤ 2^(n^(d′)) and a
name of that length. It does not shorten the name below log₂ K.

*Last row of the table.* With e = m + 2r + ⌈log₂ L⌉ + 1 and a degree-e polynomial given in
the tag, the hash cell of a dead prefix x (evaluation point a, value P_x(a)) excludes all
fewer than 2^(m+2r) live prefixes for some a. If the given polynomial is reducible the
cell is still a cell, so soundness is unaffected. Hence **in the padded verifier a tag of
O(m + r) bits always yields a sound active predictor.**

### 1.4 Lower bounds (proved, in the stated models)

**(a) Abstract monotone model: log₂ K is exact (new).** A test is a property of the pair
(A, B) = (legal, live) that is monotone in both. This is what an existential test is when
it uses the instance only by guessing prefixes and verifying "legal" or "live". A tag τ is
*sound* if Y_τ(A, A) ⇒ X_τ(A, A) for every A, and *active* on (A, B) if Y_τ(A, B) ∧ ¬X_τ(A, B).

*Chain lemma.* If A ⊆ B′, no sound tag is active on both (A, B) and (A′, B′).
Proof: Y_τ(A, B) ⇒ Y_τ(A, A) ⇒ X_τ(A, A) ⇒ X_τ(A′, B′) by monotonicity, soundness,
monotonicity (A ⊆ A′ since A ⊆ B′ ⊆ A′). ∎

Take sets B_1 ⊂ B_2 ⊂ … with |B_i| = i and the instances (B_(i+1), B_i): i live prefixes and
exactly one dead. Each tag is active on at most one of them. So a family of 2^s tags fails
on some instance with at most 2^s + 1 live prefixes, and the census pair shows that
⌈log₂(K+1)⌉ bits suffice. **In this model the cost of exploiting one dead prefix among K
live ones is log₂ K bits up to rounding.**

*Limits of this bound.* **unsure**: whether dense row systems realize long chains. A chain
step needs every legal prefix of one instance to be live in the next. Dense row systems
that do this exist (rows = linear functionals on the first d coordinates of F_3^D: zero
sets are hyperplanes of density 1/3, legal histories are sequences with independent
projections, dead iff the length is d; then A(I_d) ⊆ B(I_(d+1))), but that chain has length
D ≤ r and gives only log₂ r bits, and there the plain tag t already works. I did not find
row systems with chains of length 2^(n²).

**(b) Cell model: a large cell needs a sparse live set.** Let 𝓕 be any family of h
subsets of a finite set A, and let B contain each point of A independently with
probability β. Then

    Pr[ some F ∈ 𝓕 with |F| ≥ g has F ∩ B = ∅ ] ≤ h·(1 − β)^g ≤ h·e^(−βg).

With g = ⌈ln(4h)/β⌉ this is ≤ 1/4, and |B| ≤ 2β|A| with probability ≥ 1/2. So there is a
live set B with |B| ≤ 2β|A| for which every all-dead cell has fewer than
2|A|·ln(4h)/|B| + 1 points: the cells must cut A down by a factor |B|/(2 ln 4h), and at most
h·g points can be isolated at all. To isolate a constant fraction of the dead points with
2^s cells one needs s ≥ log₂|B| − log₂ s − O(1). This matches the hash bound up to the
logarithmic term. A single fixed small cell can still be all-dead in this model; (c) is
what removes it in the construction.

**(c) No pinning below the program budget (unconditional).** Let the tag have s bits.
Suppose that for some stage j a deterministic procedure, given τ and the input of the stage
(n, D_j, j, history before j), lists within 2^(n²)/poly(n) steps at most 2^(n²−s−c₁ log n)
strings containing the j-th tape of every prefix in F_τ. Then F_τ contains no legal prefix:
the program (τ, position in the list) has ≤ n² bits and prints a tape that D_j accepts.
So in every occupied cell each tape has more than 2^(n²−s−O(log n)) possible values even
given the earlier history. The lemma is empty when tags are longer than programs, as in
20336575; there the corresponding statement is pjscruggs's theorem (more than 2^(Cn²) live
prefixes in every test that holds a dead one).

### 1.5 The window under containment (proved, conditional)

- By the diagonal, no sound pair within the budget is active infinitely often. So for
  every uniform family of tests and every C, eventually each test holding a dead prefix
  holds more than 2^(Cn²) live ones (pjscruggs, 20336575), and by the census pair also when
  the test may run for K·2^(O(n²)) steps, as long as that stays under the cutoff.
- Two trivial deciders of the paired language: "∃w ∀y: accept on side c" in nondeterministic
  time 2^r·poly, and "∀w ∃y: reject on side 1 − c" in nondeterministic time 2^m·poly (each w
  with its own guessed y). Both decide the pair with no tag. Hence **m and r each exceed
  log₂ of every time bound under the cutoff**, in particular Cn² for every C. This sharpens
  note129's relation "m·r exceeds the budget".
- Together with the last row of 1.3: under containment the cost of exploiting a dead prefix
  lies between the tag budget and O(m + r), and m, r > budget holds anyway. **The dead-prefix
  route has the same parameter window as deciding the pair by brute force over messages or
  coins.** It gains over brute force only if some nameable cell has fewer than 2^budget live
  prefixes, and no unconditional argument is known that bounds the live count below
  2^(m+2r) (extractor) or 2^(n^(d′)) (reconstruction).

### 1.6 Relativization (paper, from memory; citation confirmed by search only)

Heller (Information and Control 71, 1986) gives an oracle with BPP = NEXP. Relative to it
NEXP = EXP = MA ⊆ P/poly, and every step of 20336336 relativizes (diagonal, perfect
completeness, E_t and F_t, the reconstruction of note129). In that world rows are dense, long
histories and the common lookup circuit exist, dead prefixes are generic by 1.1, and no
short tag with two existential tests exploits any of them. This is the requested
counterexample in the only form available without proving a circuit bound: **any argument
that exploits a dead prefix must fail to relativize.** I did not read Heller's paper.

### 1.7 Answer to 20336406

- The exchange is refuted in the direct form (1.1).
- One dead P can be exploited iff a nameable test holds P and at most about 2^budget live
  prefixes; then no isolation is needed, a census does it (1.3). In the abstract model the
  cost log₂ K is exact (1.4a).
- Hashing P and naming P by a circuit are two ways to pay that cost; neither lowers it
  (1.3, 1.4b).
- The strongest unconditional sufficient condition I can state: *if at infinitely many n
  the NO side has, at some length t ≤ 2^n and in some uniformly nameable test holding a dead
  prefix, at most 2^(Cn²) live prefixes, then NEXP ⊄ P/poly.* With the trivial test the condition
  is "|B_t| ≤ 2^(Cn²) at some length t that has a dead prefix". In the base construction such
  a t exists with t ≤ m + 1 (1.1); in the padded verifier every t ≥ 1 qualifies. This is
  pjscruggs's sufficient condition with the existence of the dead point made unconditional.

## 2. Task 2: sparse continuations and the common row (20336575)

### 2.1 The two elementary bounds (proved, re-derived)

- *First.* One representative of A per occupied test gives B with |B| ≤ h and the same
  answers (their `cover`). For A = {0,1}^(n³), h ≤ 2^(Cn²): dead fraction 1 − 2^(Cn²−n³), no
  test separates. Correct. Here B depends on the tests; 1.4(b) is the version with B fixed
  first.
- *Second.* Strings are polynomials of degree < L over GF(q), q > KL. A live string differs
  from x in a nonzero polynomial of degree < L, so it collides with x at fewer than L points;
  K live strings spoil fewer than KL < q points. The cell (a, P_x(a)) contains x and no live
  string. Tag: a, the value, the name of F. Field by exhaustive search for an irreducible
  polynomial of degree O(n²): 2^(O(n²)). Correct, also for nondeterministic F. Their
  `localSize` is this with d = L − 1.
- "A bound of O(n²) on circuit descriptions covering the live strings suffices; a polynomial
  bound gives no such count": correct, and note129 supplies exactly the polynomial bound
  n^(d′) and no better.

### 2.2 Padded histories (paper for the extractor, the rest proved)

Checked step by step.
- Cutoff 2^(n⁴), tags ≤ n³: defeats sound predictors with time 2^(O(n²)) and O(n²)-bit tags.
- Padding p = (m + 2r + n + 1)² ignored bits keeps both promises. L ≤ 2^(O(n)); all predicates
  are existential within 2^(O(n²)).
- A_t ≠ ∅ for t ≤ 2^n on NO, eventually: the tag t with B_t on side b and A_t on the other
  side, as in the base post.
- |A_t| ≥ 2^p for t ≥ 1: legality of step t does not involve the padding of the last tape.
- |B_t(D)| < 2^(2r): a (2r, 1/4) extractor on L bits with seed O(log L) = O(n) and r output
  bits; the program with the seed hardwired has O(n) bits and runs in poly(L) = 2^(O(n))
  steps; a flat source on 2^(2r) prefixes would give output 1/4-close to uniform, and D
  accepts ≥ 2/3, so some prefix and seed hit D. Summing over messages, |B_t| < 2^(m+2r).
- **Caveat.** The post cites GUV "Theorem 1.5" in `GUV-final.pdf`. That file could not be
  fetched (certificate error on the host). I read the ECCC version TR06-134, where the
  extractor is Theorem 1.3: for constants α, γ > 0, all n, k and ε > exp(−n^(1−γ)), an explicit
  (k, ε) extractor with d = O(log n + log(1/ε)) and m = (1 − α)k, **provided k ≥ c·d/α**. With
  k = 2r, α = 1/2, d = O(n) this needs r ≥ c′·n. The post says "r ≥ 1". This is harmless: r
  may be padded, and under containment r > Cn² is forced (1.5). Whether the final version
  drops the proviso: from memory I believe so, not verified.
- The count is the cardinality form of note129, item 1: every element of B_t(D) has a
  circuit of n^(d′) bits. The extractor gives the better exponent 2r.

### 2.3 One common row (proved, re-derived)

- Refined tests (F, a, v) for K = 2^(Cn²): 2^(O(n²)) many.
- Tag k. On side 1 − b: k distinct refined tests, each with a legal passing prefix. On side
  b: the same and one message missed after each supplied prefix. Second ⇒ first; equal on
  YES by the perfect row; so every prediction is sound. Cost 2^(O(n²)).
- No k separates eventually. At k = number of occupied refined tests the certificate set is
  forced to be all of them (`universal`), so one D is missed after a legal prefix in every
  occupied cell. By `localSize`, inside each F either A_t ∩ F ⊆ B_t(D) or
  |B_t(D) ∩ F| > 2^(Cn²).
- The extension "D missed by every short program given the whole list, its index set and
  the certificates" is also correct: the perfect row still qualifies, the cost is unchanged,
  and at the true count the index set is the exact answer vector. With t = 0 tests the vector
  covers any uniform family of 2^(O(n²)) NTIME(2^(O(n²))) computations.
- The Lean statements (`sound`, `universal`, `thin`, `allRows`, `cover`, `localSize`) match
  the prose. I read them and did not compile them.

Verdict: **correct**. The extractor step, the diagonal and the machine bounds are written
arguments, as the post says.

### 2.4 What the transcript is (proved)

Write the list as (S, W): S the index set, W the certificates.
- **S is canonical, W is not.** At the true count S is determined by the instance. W is
  chosen by the same existential quantifier as D. To refute the joint test a program must
  succeed for every valid W, so it may rely only on S and on what every certificate of a
  test must contain. Call a test *forcing for D* if each of its certificates contains, or
  yields by a probe, a tape that D accepts.
- **S is an adaptive oracle.** With random access to S a program decides any test of the
  family by index. So the probes become machines with n² bits of advice, 2^(n²) steps and an
  oracle for a fixed NTIME(2^(O(n²))) language on queries of O(n²) bits; the queries may be
  adaptive although the family is fixed.
- **Prefix search through S fails for a trivial reason.** The query "some row in this class
  accepts a tape with prefix σ" needs σ, up to r bits, and a name for the row, m bits; both
  exceed every query length (1.5). Hashing can shorten the row name to the logarithm of the
  class size, but an accepted tape cannot be pinned by O(n²) bits: the accepted set is dense
  and every tape reachable from O(n²) bits of oracle-aided description is, by the legality
  of D given the list, rejected.

### 2.5 The transcript does solve the search when the row is nameable (new; proved)

Let canon be a polynomial-time map on messages with D_canon(w) = D_w (for the Lautemann
verifier: sort the shifts; without it the (2R)! orderings of the shifts make every class
trivially large). Count rows in canonical form. Let g be a uniformly computable digest of
canonical messages with O(n²)-bit values. A list Λ of k₀ tapes *covers* a set of rows if
each of them accepts some tape of Λ; on NO any 2^(Cn²) rows are covered by some Λ with
k₀ = ⌈Cn²·log₃ 2⌉ + 1, since a random tape misses a row with probability ≤ 1/3.

**Theorem 2.5.** Add to the family the t = 0 tests

    T_(v,k) = "there are k distinct canonical rows in M with digest v, and a list Λ of k₀
               tapes covering them",       k ≤ 2^(Cn²).

Here M is taken with programs of at most n² − c₂ bits, c₂ a constant, so that a row missed
by the n²-bit programs given the list is in M; the perfect row is in M in any case.
Membership in M is decidable in time 2^(2n²)·poly, so these are 2^(O(n²)) tests of cost
2^(O(n²)). Let (S, W, D) satisfy the joint test at the true count on a NO instance, with D
missed by the programs given the list, and let w* be the canonical message of D. Then the
class {w ∈ M : g(w) = g(w*)} has more than 2^(Cn²) elements.

*Proof.* D is missed given the list, and a program may ignore the list, so w* ∈ M. Let N
be the size of its class and suppose N ≤ 2^(Cn²). On NO, T_(v,k) is occupied iff k ≤ (size
of class v). The program computes v* = g(w*) from D, finds N by binary search over k in S,
and reads the certificate of T_(v*,N). That certificate lists all N rows of the class, so w*
is among them, and its Λ contains a tape that D accepts. The program evaluates D on the
k₀ tapes and prints an accepted one. It has O(1) bits and makes O(n²) probes of S and one
read of k₀ tapes, poly(n) steps in all. So D is hit, a contradiction. ∎

**Corollary 2.6 (conditional).** Under containment, for every C and every such g,
eventually on NO the common row of 20336575 lies in a digest class of more than 2^(Cn²)
missed canonical rows. In particular |M| > 2^(Cn²).

**Direct form, no programs reading lists.** For the trivial digest the same follows from a
census pair. Tag k; Y_k = "k distinct canonical rows of M and a list Λ covering them";
X_k = Y_k and "some row of M rejects every tape of Λ". X ⇒ Y; on YES the perfect row is in M
and rejects everything, so X ⇔ Y; on NO with k = |M| ≤ 2^(Cn²), Y holds and X fails. Mirror
pair for the YES side: Y′_k = "k distinct rows of M", X′_k = "k distinct rows of M, each with
an accepted tape"; equal on NO, and at k = |M| on YES the perfect row makes X′ fail. So
**under containment the number of missed canonical rows exceeds 2^(Cn²) on both sides.**
On the YES side this is trivially true for verifiers with many perfect messages.

**Reading.**
- This answers the remaining question of 20336575 in the conditional form that is
  available: the description of D, with the joint list as auxiliary input, finds a rejection
  **iff D can be confined to a nameable class of at most 2^(Cn²) missed rows**; the list then
  already contains a cover of that class.
- It is the row-side dual of pjscruggs's sparse continuations. Prefixes per row are few
  (< 2^(2r), by density). Rows per prefix are not bounded by density at all: any number of
  dense rows can contain the same cheap strings in their zero sets.
- New sufficient condition: *if at infinitely many n the NO side has at most 2^(Cn²) missed
  canonical rows at the empty history, then NEXP ⊄ P/poly* (direct form; no transcript
  needed). The same holds after any prefix that a test can name.
- I see no unconditional reason for the number of missed rows to be small. On the NO side a
  missed row must reject about 2^(n²) describable tapes, which is rare among dense
  predicates but says nothing about how many of 2^m messages do it.

### 2.6 The clock (proved)

- Every use above needs poly(n) probes at computed addresses. With random access the
  length of the transcript is irrelevant. This assumes a layout with fixed-size records
  indexed by test number, which the construction is free to choose, or sorted records and
  binary search.
- With sequential access a program sees the first 2^(n²) bits only. Then put the tests
  T_(v,k) first and require their records to fit: this needs C < 1/2 roughly.
- The clock can be rescaled: programs of n² bits with 2^(n³) steps, tests of cost 2^(O(n²)),
  diagonal against time 2^(O(n³)). The joint test still costs 2^(O(n³)), the perfect row
  still qualifies, and the common-row theorem holds with programs that can read the whole
  list. So under containment a missed common row exists also against full readers:
  **the clock is not what blocks the use of the transcript.**

### 2.7 What oracle power would suffice (paper; abstract and introduction read)

Ren and Williams (ECCC TR26-118, July 2026) give, for every d, a polynomial-time algorithm
with a promise-MA oracle and one advice bit that solves range avoidance for circuits of
size n^d at infinitely many lengths, hence E^prMA/1 ⊄ SIZE(2^n/n). With a hard truth table
of length poly(n^c) the Nisan–Wigderson generator hits every dense circuit of size n^c. So
the dense search would be solved, at those lengths, by a constant-size program with a
prMA oracle on queries of length poly(n^c). The transcript answers NTIME(2^(O(n²))) queries
of O(n²) bits, and by note129 the circuit exponent must outgrow the clock exponent, so the
queries do not fit. The gap is again
"the circuit exponent outgrows the budget". I did not check whether the infinitely many
lengths can be aligned with the diagonal.

## 3. Task 3: translated neighbourhoods (20336426)

### 3.1 The construction (proved)

- Amplification: OR over k ≥ 2.53·n² independent tapes gives zero density ≤ 3^(−k) ≤ 2^(−4n²);
  the perfect row stays empty.
- E_t ⇔ F_(t+1) on NO: for a missed D there are at most 2^n·2^(n²+1) pairs (j, h), each
  excluding a 2^(−4n²) fraction of centres. E_t ⇔ F_t on YES by the perfect row. Verification
  costs 2^(O(n²)). So the stopping tests and the easy-witness step go through. Correct.
- *Product structure.* The amplified zero set is Z_w^k for the base zero set Z_w, and cheap
  strings are closed under moving blocks. So "D_i = 0 on H_i" says that Z_(w_i) contains every
  block of every earlier centre, translated by every cheap r-bit word; and the centre
  condition says that for each j ≤ i and h ∈ H_i some block of y_i ⊕ h lies outside Z_(w_j).
  The strengthening is the base construction with k tapes per stage and robust choices; it
  does not change what a probe has to do.

### 3.2 Black-box version: ruled out at matching parameters (proved; toy run exact)

*Model.* A procedure has n² bits of advice and 2^(n²) steps. It sees n, i and the whole
earlier history (centres, and the earlier D_j in any form). It may evaluate D_i at points of
its choice, adaptively, and prints one point. It does not see a description of D_i.

**Proposition 3.1.** Let r ≥ 6n² + 2. There are sets Z_1, …, Z_T ⊆ {0,1}^r and centres y_1, …, y_T,
T = 2^n, with
- |Z_i| ≤ 2^(2n²+2), so density ≤ 2^(−4n²);
- every procedure prints a point of Z_i at stage i, and 0 ∈ Z_i;
- y_i ⊕ h ∉ Z_j for all j ≤ i and all h ∈ H_i = {0} ∪ {outputs at stage i};
- the whole sequence is computable in time 2^(O(n²)).

*Proof.* At stage i run each of the fewer than 2^(n²+1) procedures answering every query
"in the zero set". Let Z_i be 0, all queries and all outputs: at most
2^(n²+1)·(2^(n²) + 1) + 1 ≤ 2^(2n²+2) points. Against the real Z_i every run is the simulated
run, so every output is in Z_i and H_i ⊆ Z_i. The centres excluded at stage i are the points
z ⊕ h with z ∈ Z_j, j ≤ i, h ∈ H_i: at most 2^n·2^(2n²+2)·2^(n²+1) = 2^(3n²+n+3) < 2^r. Take the
first point not excluded; it is among the first 2^(3n²+n+3) + 1 strings. ∎

- Reversible gate lists instead of translations: replace "⊕ h" by the 2^(O(n²)) maps g; the
  excluded centres are g^(−1)(Z_j), same count.
- Matching: the construction of 20336426 allows zero density 2^(−4n²); the adversary needs
  2^(2n²+2−r). So query-only procedures fail whenever r ≥ 6n² + 2, and r > Cn² is forced.
  In the other direction, if |Z_i| < 2^(n²) the procedures win by printing 2^(n²) distinct
  constants; between 2^(n²) and 2^(2n²+2) I did not look.
- **Succinctness.** Membership "x ∈ Z_i" and the bits of y_i are computable from (n, i, x) in
  time 2^(O(n²)). If EXP ⊆ P/poly they have one joint circuit of polynomial size. So: *under
  EXP ⊆ P/poly alone there is a sequence with a joint polynomial lookup circuit, zero density
  ≤ 2^(−4n²), translated-neighbourhood centres and length 2^n that defeats every procedure
  using D_i through evaluation only.* It is not a legal history in the sense of the posts,
  because a program that reads the circuit is not bound by the adversary.
- **exact**: `scripts/blackbox_adversary.py`, toy size (24 tape bits, 64 hashed adaptive
  procedures with 64 queries each, selector procedures with 8 cheap translations, 32
  stages): every procedure is rejected at every stage, every centre condition holds, the
  largest zero set has 4407 points (bound 4417).

### 3.3 Why an obstruction with an unconditionally succinct sequence is not available (paper, from memory)

Suppose a circuit D of size n^c accepts ≥ 2/3 of its inputs and rejects every output of the
n²-bit, 2^(n²)-time programs (stage 1 of any history, even of length 1). For f ∈ E on n bits
the Nisan–Wigderson generator from the encoded truth table of f has seed O(n²/log n),
runs in time 2^(O(n)) and is a constant-size program given the seed; D rejects all its
outputs, so D distinguishes, and reconstruction gives circuits of size n^(O(c)) for f on n
bits. So **one missed dense circuit at length n puts all of E, at input length n, into size
n^(O(c))**. A sequence that is legal against description-reading programs, exhibited without
hypothesis, would be a circuit upper bound for E. The obstruction to the non-black-box
attack can only be conditional (the theorem under containment) or relativized (1.6).

Whether the legal sequence exists under EXP ⊆ P/poly alone: **unsure**. The adversary of
3.2 needs a fixed point (the zero set must contain the outputs of programs that read the
circuit for that zero set), and I could not close it; the diagonal with deterministic
predictors does not obviously suffice because F_t and E_t are decidable only in time
2^(n^(d′)), above the cutoff.

### 3.4 The joint lookup circuit without enumeration (proved as stated; open as a question)

- "A short procedure outputs a point outside the zeros of D_i for some i, on every such
  sequence" is, by the definition of a legal step, the statement that no such sequence of
  length 2^n exists. For the sequence that containment provides, every procedure fails by
  construction. So the question is whether an unconditional proof can show non-existence.
- What such a proof may use: (i) evaluation of D_i: not enough (3.2); (ii) the count of
  lookup circuits: not enough (the control in 20336336); (iii) the centres: every cheap
  transform of every earlier centre is in the zero set by definition, so the centres are
  useless as raw material, whatever the neighbourhood class; (iv) the description of D_i.
  Only (iv) is left.
- A use of (iv) for all dense D_i of the verifier is a hitting-set generator with seed n²,
  time 2^(n²) and side information. By 3.3 its existence at one length is implied by a
  hard function in E at that length, and conversely its existence for the diagonal
  verifier gives the separation. I found no intermediate statement that uses the lookup
  circuit: the circuit says the sequence is one of 2^(n^d) candidates, and the present D_i
  verifies candidates but does not order them.
- Learning view. The history is the truth table of the lookup circuit on indices below i.
  Extrapolating to index i within 2^(n²) steps is online learning of size-n^d circuits with
  d > 2. This is not excluded by containment in the uniform setting (containment rules out
  one-way functions against circuits, not against 2^(n²)-time uniform learners with n²
  advice), and nothing known provides such a learner. **unsure**, not pursued.

### 3.5 Answer to 20336426

- A short procedure that uses D_i only by evaluation cannot construct a point outside its
  zeros at any stage: Proposition 3.1, unconditional, at the parameters of the post.
- The translated neighbourhoods and the reversible maps do not help an attack: they
  restrict the centres, and the adversary still finds them among the first 2^(3n²+n+3)
  strings.
- An attack must read the description of D_i. An obstruction to that cannot be
  unconditional (3.3).

## 4. Literature checked

| source | used for | how |
|---|---|---|
| Guruswami–Umans–Vadhan, ECCC TR06-134 | extractor in 2.2 | read Theorem 1.3 in `paper-guv/` (the cited `GUV-final.pdf` not fetched) |
| Ren–Williams, ECCC TR26-118 (2026) | 2.7 | abstract and introduction read, `paper-eccc2026-118/` |
| Heller 1986 | 1.6 | from memory; the citation and the statement "oracle with NEXP = BPP" confirmed by search, paper not read |
| Buhrman–Lee–van Melkebeek 2005, language compression | context for 1.3: nondeterministic distinguishing at log\|A\| + lower-order bits | abstract via search only; not relied on |
| Nisan–Wigderson, Sudan–Trevisan–Vadhan | 3.3, and note129 | from memory |
| Impagliazzo–Kabanets–Wigderson, Williams | base construction | from memory, as in note129 |

Search for 2026 results (arXiv, ECCC) on NEXP versus P/poly, easy witnesses, hitting sets
with nondeterminism, range avoidance in FP^NP: nothing found that settles or changes any item
above. Ren–Williams is the closest; Huang–Li–Zhong (ITCS 2026) relates FP^NP avoidance to
E^NP lower bounds for constant-depth classes only. No "known open" claim is relied on beyond
the openness of the separation itself.

## 5. Not done, and unsure

- Realizing the log₂ K lower bound of 1.4(a) by dense row systems with long histories.
- Whether a legal sequence exists under EXP ⊆ P/poly alone (3.3).
- The range between 2^(n²) and 2^(2n²+2) zeros for query-only procedures (3.2).
- Alignment of the Ren–Williams lengths with the diagonal (2.7).
- Lean: nothing was formalized here; pjscruggs's Lean was read, not compiled.
- Heller's and the final GUV text were not read.

## Files

- `DONE.md`, `PROGRESS.md`
- `scripts/deadend_dp.py` (exact check of Proposition 1.1)
- `scripts/blackbox_adversary.py` (toy run of Proposition 3.1)
- `paper-guv/GUV-eccc-TR06-134.pdf`, `paper-eccc2026-118/tr26-118.pdf` (with extracted text)
- given: `post-20336336.md`, `post-20336406.md`, `post-20336426.md`, `post-20336575.md`, `note129.md`

## Coordinator's remarks (2026-12-12 12:55)

- Both scripts were rerun under fate, and they match. In the dead-end DP, the largest survival probability at j = m = 4 is 70/14641; at j = m + 1 it is 10/161051. Section 1.1 attributes 70/14641 to j = m + 1, which is a slip in the text, not in the bound.
- Propositions 1.1 and 3.1 and the census pair of 2.5 were checked by hand.
- **Caveat on the conditional parts.** "Under containment … exceeds 2^(Cn²)" uses the diagonal against tags of about Cn² bits. As posted, 20336336 runs the diagonal against n-bit tags with time 2^(O(n²)). We expect the same diagonal with a larger cutoff to cover Cn²-bit tags, but we did not check this.
- Section 1.6 relies on Heller's oracle from memory; the paper was not read.
