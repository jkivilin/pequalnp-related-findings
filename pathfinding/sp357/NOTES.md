# 357 notes: Zhou, arXiv 2611.38525v3, Section 7.3 (claimed superlinear Boolean circuit bounds)

Executor: Opus, 2026-12-18, started 11:25 (local). Brief: PLAN.md. Paper file:
side-project347_workdir/papers/arxiv_2611.38525.{pdf,txt} (v3, 7 Dec 2026; arXiv abs page fetched
again 18 Dec 11:30 into papers/arxiv_2611.38525_abs_20261218/: versions v1 28 Nov, v2 2 Dec, v3 7 Dec;
no v4; comments field "160 pages, 6 figures, abstract shortened to meet arXiv requirements"; no journal
ref, no DOI) [cited].

Labels: [cited] = quoted from a source (page and statement given); [by hand] = our own derivation;
[computed] = scripts/check_sec73.py; [from memory] = background not re-checked today.
Formulas are read from the PDF (pages rendered), not from the text extraction, which drops exponents
(the .txt shows "2w words" and "m = 2h+1" where the PDF has 2^w and 2^(h+1)).

Section 7.3 is pp. 141-146 (plus Remark 7.23 on p. 147). It needs from earlier sections only the array
notation Arr_N(K) and the concatenation product (x)_C (Definition 2.1, p. 19). So the 15-page stop rule
does not trigger: the whole section was read.

---------------------------------------------------------------------------------------------------
## T1. Definitions and statements (exact quotes)

### Definition 7.13 (exact trivalent bit network), p. 141 [cited]
Sentence before: "We establish the transfer from Boolean circuits to exact networks and apply it to list
distinctness and satisfiability."
Text: "Fix a finite field K. A bit network consists of finitely many vertices v, each carrying a table
A_v : {0,1}^{u_v} -> K for a nonnegative integer arity u_v. An internal wire pairs two distinct argument
positions, with each position in at most one pair; each remaining position gives one exterior wire. The
exterior positions have a fixed order. Loops, parallel wires and disconnected networks are allowed.
For fixed values of the exterior bits, assign a common internal bit value to the two positions of each
paired wire, multiply all local table entries, and sum over the internal bit assignments. The resulting
array is the tensor represented exactly by the network.
The network is trivalent if u_v <= 3 at every vertex. For a positive integer N and an array
T in Arr_N(K) of format (2, ..., 2), let vol_K(T) be the minimum of the sum of the numbers of vertices,
internal wires and exterior wires over all trivalent bit networks representing T exactly (with value
+infinity if there is no such network)."
Sentence after (end of the definition): "The vertex-plus-exterior-bit size and the volume are equivalent
up to absolute constant factors for trivalent networks, since each vertex is incident to at most three
wire ends."

Reading [by hand]: legs are bits (local dimension 2); tables take values in a finite field K and are
arbitrary (not 0/1 only); "exact" = equality of the contracted array with T, entry by entry, in K;
"volume" = #vertices + #internal wires + #exterior wires, minimized over trivalent networks. Every
internal wire is summed over {0,1}; there is no other hidden variable.

### Definition 7.14 (truth tensor), p. 141 [cited]
"For a positive integer N, finite field K, and Boolean function f : {0,1}^N -> {0,1}, its truth tensor
array over K is T_f = sum_{x in {0,1}^N} f(x) (x)_C_{i=1..N} e_{x_i}, where (e_b)_{b in {0,1}} is the
bit-indexed standard basis of K^2 and the values of f are interpreted as 0, 1 in K. Thus T_f is the array
of values of f, not its array of multilinear polynomial coefficients. It is an N-th order tensor array of
format (2, ..., 2), even for the identically zero function."
(x)_C is concatenation (Def. 2.1(3), p. 19: "(A (x)_C B)_{a1..ak,b1..br} = A_{a1..ak} B_{b1..br}"), so
T_f has entry f(x) at index x: one leg per input bit, the field is any finite K, the truth table itself.
Sentence after: "Throughout this subsection a Boolean circuit is an acyclic directed network with one
output, arbitrary gates of fan-in at most two (the full binary basis), and unrestricted fan-out. Its size
is the number of non-input gates; its depth is the maximum number of gates on a path to the output."

### Lemma 7.15, p. 142 [cited]
Before: "By logspace uniformity we mean that a deterministic logspace transducer on input 1^N generates
the description of the circuit at length N."
"Lemma 7.15 (Boolean circuits as exact networks). Let f : {0,1}^N -> {0,1} have a Boolean circuit of size
s with arbitrary gates of fan-in at most two and unrestricted fan-out. Then over every finite field K, its
truth tensor satisfies vol_K(T_f) = O(s + N)."
After the proof: "In fact, the volume is finite for every bit-indexed array over a finite field."
Then: "This is the circuit-to-network construction used in [Ope26d, Proposition 2.3]. Weis [Wei26]
already observed that this construction and the list-distinctness theorem of the same paper give a
superlinear Boolean circuit lower bound."
Model: full binary basis B2, fan-in <= 2, any fan-out, nonuniform, one circuit, size = #non-input gates.
Quantifiers: every f, every circuit, every finite field. Constant: unstated O(); we get 10s + 3N + 5 (T2).

### Lemma 7.16, pp. 142-143 [cited]
Before: "The same construction represents encoded functions with some input bits summed out. This will
let the decision circuit be used once, with its selector inputs left as internal wires."
"Lemma 7.16 (encoded selector contraction). Let a size-s Boolean circuit compute f : D -> {0,1} on a
domain D subset {0,1}^M, and let a size-b encoding circuit E : {0,1}^{n+r} -> {0,1}^M satisfy E(x,z) in D
for all inputs (n >= 1, r >= 0). For a finite field K and fixed unary tables w_j : {0,1} -> K
(1 <= j <= r), the bit-indexed array T(x) = sum_{z in {0,1}^r} (prod_{j=1..r} w_j(z_j)) f(E(x,z))
satisfies vol_K(T) = O(s + b + n + r)."
After: "For a promise circuit, the domain condition concerns every exterior and selector assignment. The
volume lower bound therefore transfers to circuit size after subtracting the encoding and wire costs."

### The imported bound (49), p. 143 [cited]
Before: "The common lower-bound input for the next two applications is the list-distinctness
exact-network theorem of [Ope26d, Theorem 2.2]."
"For an integer w >= 1, let D_w be the indicator that a list of 2^w words, each of length 2w bits, has no
repeated word, and put N_w = 2w 2^w. Over the binary field there is a constant eta > 0 such that for every
sufficiently large w, vol_F2(T_{D_w}) > N_w w^eta. (49)"
After: "We will use this volume bound itself both for Weis's Boolean circuit consequence and for a network
reduction to the tagged-permutation tensor."
Field: F_2 only. Quantifier: one eta > 0, all sufficiently large w. Not proved in this paper.

### Theorem 7.17, p. 143 [cited]
"Theorem 7.17 (superlinear Boolean circuit lower bound [Wei26]). There are a constant eta > 0 and a
logspace-uniform AC0 language requiring Boolean circuits of size Omega(N (log2 N)^eta) for every
sufficiently large input length N, with fan-in at most two and unrestricted fan-out. In particular,
P not-subset SIZE(O(N)), where P is the class of deterministic polynomial-time languages and SIZE(O(N))
denotes the class admitting nonuniform Boolean circuits of size O(N) in the stated bounded-fan-in model."
Proof (quoted start): "By (49) and Lemma 7.15, a Boolean circuit for D_w requires Omega(N_w w^eta) gates.
Since w = Theta(log2 N_w), this is the desired size lower bound." Then the AC0 upper bound and the
padding to all lengths ("choose the largest w with N_w <= N and ignore the remaining bits ... Fixing the
ignored input bits to zero converts any circuit for the new length back to a circuit for D_w with no
increase in size").
After: "Remark 7.18. Theorem 7.17 excludes linear-size fan-in-two circuits for an explicit
logspace-uniform AC0 language, where the AC0 upper bound uses unbounded fan-in."
Model: B2, fan-in <= 2, unrestricted fan-out, nonuniform circuits; the language is logspace-uniform AC0.
Quantifiers: one eta, ALL sufficiently large N (not just infinitely many). eta is the eta of (49).

### Definition 7.19, Lemma 7.20, p. 144 [cited]
Before: "We then represent it by summing over the internal selector bits of a network for an encoded
satisfiability predicate, using one copy of the decision circuit."
Def 7.19: I_h = {0,1}^h, n = 2^h; Tag(h,h) is the truth tensor of the predicate on n records (j_i, x_i)
(j_i, x_i in I_h) and an array (y_j)_{j in I_h}: "Its value is one if i -> j_i is bijective from [n] onto
I_h and x_i = y_{j_i} for every 1 <= i <= n, and zero otherwise." Order 3nh.
"Lemma 7.20 (tagged-permutation network bound). There are constants eta_0, c > 0 such that for all
sufficiently large h and n = 2^h, vol_F2(Tag(h,h)) >= c n h^(1+eta_0) over the binary field."
Proof ends: "vol_F2(T_{D_h}) <= 2 vol_F2(Tag(h,h)) + O(nh). The bound (49) gives
vol_F2(T_{D_h}) > 2nh^(1+eta) for all sufficiently large h. Taking eta_0 = eta proves the lemma."
After: Definition 7.21.

### Definition 7.21 and Theorem 7.22, pp. 145-146 [cited]
Def 7.21: m clauses of exactly r literal records, each "one sign bit (zero for positive, one for
negative) followed by a variable name in {0,1}^w"; "length M = mr(w + 1)"; "All bit strings are valid
names, and repeated variables, literals and clauses are allowed." "The variables of the formula are
exactly the names that occur in it."
Before Thm 7.22: "A formula with one satisfying assignment would then have more than one whenever u > 0."
"Theorem 7.22 (satisfiability on fixed-width variable names). There exist constants eta_0, c > 0 such
that for every sufficiently large integer h, every fan-in-two Boolean circuit deciding SAT or
promise-USAT in the encoding of Definition 7.21, on m = 2^(h+1) clauses of width r = 1 with w = 2h + 1
name bits, requires at least c M (log2 M)^eta_0 gates, where M = mr(w + 1). Both bounds hold for
unrestricted fan-out. The same asymptotic bound also holds in the width-3 version with the same m, w and
length 3M, allowing repeated literals."
After: "Remark 7.23. Yianni and Allahyar [YA26] obtain a (17/7)M - O(M log2 log2 M / log2 M) lower bound
for binary-encoded 3-SAT over the full binary basis when m = 2^w - 1 clauses are encoded using w-bit
identifiers from an available universe of m variables. Theorem 7.22 gives a superlinear bound with a
larger name universe".
Quantifiers: only the lengths M_h = 2^(h+1)(2h+2) (and 3 M_h), all large h; not every length.

### Theorem 1.16, p. 18 [cited]
Same content as 7.17 + 7.22 ("There exists eta > 0 such that a logspace-uniform AC0 language requires
Omega(N (log2 N)^eta) gates for all sufficiently large input lengths N. ... satisfiability of
m = 2^(h+1) unit clauses with (2h + 1)-bit variable names requires Omega(M (log2 M)^eta_0) gates, where
M = m(2h + 2)"). After: "Weis's proof of the first assertion [Wei26] uses the network bound for list
distinctness in [Ope26d]."

---------------------------------------------------------------------------------------------------
## T2. Lemma 7.15 and 7.16, followed completely [by hand]; hub statement in words

Construction (paper's, made explicit). Gate g of arity a in {0,1,2}: vertex with table
1{c = g(inputs)} of arity a + 1 <= 3. A source (input bit or gate output) with k consumers (gate-input
incidences, repeats counted, plus the output pin if it is the output):
- gate output: k = 0 -> close with a unary table (1,1) (the paper's proof does not mention dead gates;
  sum_c 1{c = g(a,b)} = 1, so this is harmless; alternatively delete dead gates); k = 1 -> one wire;
  k >= 2 -> a chain of k - 1 three-index equality tables (k + 1 free positions).
- input bit: k = 0 -> unary (1,1) whose position is the exterior wire (paper: "a constant-one table at an
  unused input"); k = 1 -> the consumer position itself is exterior; k >= 2 -> chain of k - 1 equality
  tables, one free position exterior.
- output: a unary pin (0,1).
Correctness: for fixed exterior x, any internal assignment with nonzero product has all copies equal
(equality tables) and every gate output equal to the gate value (gate tables); by induction along the
topological order there is exactly one such assignment, and its product is pin(f(x)) = f(x). All entries
are 0 or 1, so the sum is exactly f(x) in every characteristic. This is complete; I found no gap other
than the dead-gate remark above.
Count: incidences <= 2s + 1; equality vertices <= 2s + 1; unary closers <= N + s; so vertices
V <= 4s + N + 2, internal wires <= (3V - N)/2, volume <= 2.5V + N/2 <= 10s + 3N + 5. Observed
maximum vol/(s + N) on 400 random circuits: 6.25 [computed].

Lemma 7.16: compose E (size b) and the circuit (size s) into one circuit on n + r inputs of size
<= s + b, apply 7.15 (exact on every (x,z) because E(x,z) in D, where the circuit equals f), then pair
each selector exterior wire with a unary vertex w_j: r more vertices, r exterior wires become internal.
The contraction is sum_z prod_j w_j(z_j) f(E(x,z)). Complete. Note: the circuit may be wrong outside D;
that is why the hypothesis "E(x,z) in D for all inputs" is needed, and it is checked in 7.22 (all F_z
satisfy the promise).

Observation [by hand], not in the paper as stated: over F_2 the volume is, up to constant factors, the
size of parity-nondeterministic circuits. (=>) Lemma 7.16 with E = identity and w_j = 1: if
f(x) = XOR_{y in {0,1}^r} C(x,y) with C of size s, then vol_F2(T_f) = O(s + N + r). (<=) Given a
trivalent F_2 network of volume V for T_f, every table is a 0/1 relation on <= 3 bits and the product is
their AND, so f(x) = XOR over internal assignments sigma of AND_v A_v(x, sigma): a parity circuit with
<= V witness bits and O(V) gates. Hence "(49) for some eta > 0" is equivalent to "for some eta > 0,
every parity-nondeterministic fan-in-2 circuit for D_w has Omega(N_w w^eta) gates plus witness bits"
(the eta may shrink by an arbitrarily small amount going back, absorbing constants). So the imported theorem is a superlinear bound in a model at least as strong as
deterministic circuits (parity-of-witnesses circuits). This is a restatement, not a check of (49);
second reader please confirm.

Hub statement in words (PEqualNP.CircuitLowerBounds.Circuit, Defs/CircuitLowerBounds.lean) [by hand]:
"For every n, every finite field K and every Circuit C each of whose gates reads at most two wires
(g.inputs.length <= 2, any GateOp: and, or, not, mod m, maj), there is a trivalent bit network over K with
exterior wires indexed by Fin n whose value at x equals (if C.eval x then 1 else 0) for every x of length
n, and whose volume is at most 10 * C.size + 3 * n + 5."
Hub-specific points: every hub gate with <= 2 inputs computes a function of <= 2 bits, so its table is
1{c = op.eval [a,b]}; a reference to a wire index >= (current wire count) reads false in the hub and
becomes a constant input (fix that argument of the table: arity drops); an output index past the last
wire gives the constant false (network: a single arity-0 table 0, or pin of a constant gate); repeated
inputs [i, i] are two incidences of one source. The hub's SIZE uses only {and, or, not} with fan-in <= 2,
a sub-basis of B2 with the same size measure, so a B2 lower bound applies to the hub's SIZE directly.
What a network has to be in Lean (sketch): V : Nat; arity : Fin V -> Nat (<= 3); table v :
(Fin (arity v) -> Bool) -> K; a labelling of positions by Fin n (exterior, each used exactly once) or
Fin W (internal wire, each used exactly twice); value x = sum over sigma : Fin W -> Bool of
prod_v table v (labels); volume = V + W + n.
The hub-specific handling above is checked on 300 random hub circuits [computed, T5 part E].
Lean: not attempted. Estimate: definitions ~60 lines; Lemma 7.15 (straight-line program -> network, sum
collapses to one term) several hundred to ~1500 lines. Over the one-hour limit.

---------------------------------------------------------------------------------------------------
## T3. Map of imports and dependency chain

Inside Section 7.3 [by hand, from the proofs as written]:
| statement | used in | proof location | status |
|---|---|---|---|
| Lemma 7.15 (circuit -> network) | 7.17, 7.20, 7.16 | this paper p. 142 ("used in [Ope26d, Prop. 2.3]") | followed completely |
| Lemma 7.16 (selector contraction) | 7.22 | this paper pp. 142-143 | followed completely |
| (49) list-distinctness volume bound | 7.17, 7.20 | [Ope26d, Theorem 2.2]; NOT proved here | imported |
| Theorem 7.17 | Thm 1.16 | this paper p. 143 given (49); credited to [Wei26] | followed completely given (49) |
| Lemma 7.20 (Tag bound from (49)) | 7.22 | this paper pp. 144-145 | followed completely given (49) |
| identity (50), encoding, Thm 7.22 | Thm 1.16 | this paper pp. 145-146 | followed completely given 7.20 |
| [Ope26d, Section 4.1] tagged permutations | only "related" | not used | - |
| Remarks 7.18, 7.23 citations ([LY22], [MS26], [Ope26b, Cor 1.4], [CGGM26], [Bha26], [PF79], [AFKL19], [BH26], [ZLL26], [YA26]) | context only | not used in any proof | - |

Earlier sections of the paper: not used by Section 7.3 except notation (Def. 2.1).

The imported statement, exactly as used: (49) above, over F_2, D_w on 2^w words of 2w bits,
N_w = 2w 2^w, one eta > 0, all large w. Zhou gives no value of eta [cited, p. 143].
Form in the source, secondary report only (neoteo.com, 5 Dec 2026) [cited, secondary, not checked
against [Ope26d]]: "For each finite field k, the manuscript claims there is a positive constant sigma
that depends only on k" ... "vol_k(D_w^(x)t) > t*n_w*w^sigma", i.e. a bound for t independent copies;
Zhou uses t = 1, K = F_2.

Sources and public status [cited from Zhou's bibliography, p. 157-159, plus news pages]:
- [Ope26d] "OpenAI. The matrix multiplication exponent is nine fourths. OpenAI Math Release, November 24,
  2026. Manuscript." Not on arXiv as far as our searches show. Two news pages link it as a PDF inside the
  openai/math GitHub repository (preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-
  24-2026/paper.pdf). Not opened (repository rule). Not refereed: "There has been no peer review."
  (Pillitteri, 4 Dec) [cited]. Lean: Pillitteri: "The formal version of Theorem 2.2 is included in
  OpenAI's Lean development." [cited, secondary; not checked]. Zhou's [Ope26j] points to a formalization
  scope page in the same repository (not opened).
- What [Ope26d, Thm 2.2] rests on: Pillitteri: "Theorem 2.2 rests on two companion manuscripts, also
  unreviewed" [cited, secondary]; Zhou names [Ope26c] (Euclidean geometry in the asymptotic spectrum)
  alongside [Ope26d] for the geometric realization of spectral points (p. 3) [cited]. Which statements of
  [Ope26c] the proof of Thm 2.2 uses: not checked (manuscript not read).
- [Wei26] "Daniel Weis. The list-distinctness theorem behind omega = 9/4 implies superlinear Boolean
  circuit lower bounds. Manuscript, November 25, 2026. Manuscript and formalization repository." Only on
  GitHub per the news pages; no abstract page found elsewhere. Not opened. Not refereed. Per Pillitteri,
  Weis "reports having recompiled it, found that it uses only the system's standard axioms" and
  "formalized Weis's own bound on top of it, with weaker constants" [cited, secondary; self-report].
- [Ope26b, Corollary 1.4]: an earlier claimed Omega(N sqrt(log2 N)) bound "at infinitely many lengths
  for a language in E^NP" (Zhou p. 143-144) [cited]; context only.

Dependency chain (directions explicit):
  [Ope26c] + companion manuscript(s)  =>  [Ope26d, Thm 2.2] (list-distinctness volume bound, any finite
  field, t copies)
  [Ope26d, Thm 2.2] => omega >= 9/4 in [Ope26d] (secondary reports: "proof by contradiction",
  "finally invoke Theorem 2.2, which forbids exactly those savings") [cited, secondary]; with the upper
  bound [Ope26a] this gives omega = 9/4.
  [Ope26d, Thm 2.2] with t = 1, K = F_2  =  (49)  =>(Lemma 7.15)  Theorem 7.17 [Wei26]
  (49)  =>(reduction, Lemma 7.20)  Tag bound  =>(Lemma 7.16, identity (50))  Theorem 7.22.
Key answer: the Boolean bounds need only (49), the list-distinctness network bound for one list over
F_2. They do not use omega = 9/4, the upper bound [Ope26a], or the matrix-multiplication lower bound;
in [Ope26d] the dependence runs the other way (Thm 2.2 is an input to omega >= 9/4) [by hand from Zhou's
proofs; direction in [Ope26d] from secondary sources only].
Not checked: (49) / [Ope26d, Thm 2.2] and everything it rests on. Reason: the manuscript is available
only inside a code repository, which the brief keeps closed; no paper copy elsewhere was found.

---------------------------------------------------------------------------------------------------
## T4. Theorem 7.22's reduction [by hand, then computed]

Encoding (p. 145): n = 2^h records (j_i, x_i) and payloads y_j; selectors z_j. F_z has 2n unit clauses:
positive (0, j_i, x_i) for every record; negative (0, j, y_j) if z_j = 1 and (1, j, 0^h) if z_j = 0.
- Length: m = 2n = 2^(h+1) clauses, name length w = 1 + h + h = 2h + 1, so
  M = m(w + 1) = 2^(h+1)(2h + 2) = 2n(2h + 2), as claimed [by hand; computed len = 2n(2h+2)].
- SAT of a unit formula = no name occurs with both signs. Positive names start with 0; negative names
  with z_j = 0 start with 1. So F_z is unsatisfiable iff some j with z_j = 1 has (j, y_j) among the
  records, i.e. U(F_z) = prod_{j: z_j=1} (1 - A_j) [by hand].
- Promise: in a satisfiable unit formula every occurring variable is forced, and variables are exactly
  the occurring names, so each F_z has 0 or 1 models [by hand; computed by model counting, h = 1, 2].
- (50): sum_z prod_j (-1)^{z_j} U(F_z) = prod_j (1 - (1 - A_j)) = prod_j A_j, and prod_j A_j = Tag
  because the n pairs (j, y_j) are distinct and there are n records [by hand; computed exhaustively for
  h = 1, on 3000 random and planted inputs for h = 2 and 300 for h = 3, all z, with a generic decider
  that parses the bit string].
- Linear size: encoding circuit = copies, constants, one NOT per selector (namespace bit) and one AND per
  payload bit of a negative name: n h + n + O(1) gates, so b = O(nh) = O(M). Network volume
  O(s + nh + 3nh + n) = O(s + M). With Lemma 7.20, s >= c n h^(1+eta_0) - O(nh); since
  M = 2^(h+2)(h+1) and log2 M = Theta(h), s = Omega(M (log2 M)^eta_0) [by hand]. Confirmed.
- Lemma 7.20's contraction: T_{D_h}(u,v) = sum_{J,A,B} Tag(J,u;A) Tag(J,v;B) 1{(a_j,b_j) strictly
  increasing}: a nonzero term needs J bijective with (a_{j_i}, b_{j_i}) = (u_i, v_i); strict increase
  then holds for exactly one J if the words are distinct and for none otherwise [by hand; computed
  exhaustively for h = 1 and h = 2 (all 65536 inputs)]. The joins need only direct wires (each shared
  bit occurs in exactly two of the three networks), so vol(T_{D_h}) <= 2 vol(Tag) + vol(order check).
  With N_h = 2nh, (49) gives vol(T_{D_h}) > 2nh * h^eta = 2n h^(1+eta), as the paper says [by hand].

Are the hard instances trivially decidable? Yes, with one nuance [by hand]:
- r = 1: at these lengths every input is a list of m unit clauses, and unit-clause SAT is "no name with
  both signs": an AC0 predicate (compare all pairs). So the r = 1 statement is a lower bound for an AC0
  language, of the same list-distinctness kind as 7.17. 347's "P-type" is correct and can be sharpened
  to "AC0".
- r = 3: a circuit for the width-3 encoding must decide every 3-CNF with m = 2^(h+1) clauses over
  (2h+1)-bit names at length 3M, so the bound is formally a lower bound for 3-SAT circuits at those
  lengths. But the proof only uses the triplicated unit formulas (an AC0 subfamily); the hardness comes
  from list distinctness, not from NP-hardness. A 3-SAT bound of the same size follows from any AC0
  bound through a linear-size, linear-length reduction; Theorem 7.22 supplies such a reduction for this
  encoding (Remark 7.23 makes the same point about conversions).

---------------------------------------------------------------------------------------------------
## T5. Computation [computed]
scripts/check_sec73.py (run through fate, output scripts/check_sec73.out), numpy 2.3.5:
- A: 400 random B2 circuits (N <= 4, s <= 5; constant, unary and binary gates, repeated inputs, outputs
  that are inputs or inner gates): network built as in Lemma 7.15, structure checked (each position in at
  most one wire, arity <= 3, exterior = free positions), contracted with numpy.einsum over the integers:
  equal to the truth tensor exactly (0/1), hence over every field. Volume <= 10s + 3N + 5 in all cases;
  max vol/(s+N) = 6.25.
- E: the hub's own semantics (Python mirror of Circuit.wires/eval and GateOp.eval: and, or, not,
  mod m for m = 0..3 with Lean's n % 0 = n, maj; inputs pointing at nonexistent wires read false; output
  index past the end reads false), fan-in <= 2: translated gate by gate to B2 tables, network built,
  contracted: 300 random cases equal hub eval; volume <= 10 (size + 1) + 3n + 5 (the +1 is one constant
  gate when the output index is past the end); max vol/(size+n) = 5.0.
- B: Lemma 7.16 with E = identity and w_j(z) = (-1)^z, over F_2 and F_3: 200 random cases OK.
- C: Lemma 7.20 identity, h = 1 by brute force over J, A, B; h = 2 for all 65536 inputs by matrix
  contraction.
- D: Theorem 7.22 encoding, length, promise and identity (50) (see T4).
scripts/mutation_test.py (output scripts/mutation_test.out): four deliberate bugs (pin (1,1), broken
equality table, missing namespace bit, non-strict order in 7.20) are all detected.
This checks our reading of the definitions and of the in-paper steps, not (49).

---------------------------------------------------------------------------------------------------
## T6. Discussion since publication (searches 18 Dec 2026, 11:28-11:33 local)
Searches (6, the limit):
1. Weis "list-distinctness" superlinear Boolean circuit lower bounds
2. "Asymptotic Spectral Geometry and the Complexity of Tensors" Zhou
3. "The matrix multiplication exponent is nine fourths" OpenAI list distinctness Theorem 2.2
4. computationalcomplexity.org OR emanueleviola.wordpress.com OR rjlipton superlinear circuit lower
   bound element distinctness 9/4 December 2026
5. mathoverflow OR cstheory.stackexchange superlinear Boolean circuit lower bound list distinctness
   tensor network OpenAI Weis
6. "2611.38525" OR "Weis" "superlinear" circuit lower bound tensor network volume arXiv 2612
Pages read (fetches): arXiv abs 2611.38525; pasqualepillitteri.it (4 Dec); xenospectrum.com (25 Nov);
neoteo.com (5 Dec); blog.computationalcomplexity.org front page; emanueleviola.wordpress.com front page.
preprints.org 202611.0576 v4 (Bhattacharjee; search snippet: retitled toward element distinctness,
"trivalent tensor network of volume 3N+10g+4") returned a bot-check page; a retry with a browser user
agent was refused by the permission system and not repeated. Not read.

Findings [cited]. Caveat: web quotes are as returned by the page-fetch tool, which extracts text through
a model; they were not compared byte for byte with the pages. The arXiv data come from the raw HTML.
- arXiv: v3 (7 Dec) is the latest; no v4, no journal ref, comments field has no retraction or caveat.
- No MathOverflow or CS Theory SE thread found; no Lipton-Regan post found; no citing paper found other
  than the Bhattacharjee preprint lead (unread).
- No confirmation by a named independent expert, no dispute, no retraction found.
- Pillitteri, 4 Dec, section "Has it been verified?": "There has been no peer review." "Neither OpenAI's
  preprint nor Weis's note has gone through a journal or a conference." "Theorem 2.2 rests on two
  companion manuscripts, also unreviewed". Also: "In its favor is the Lean verification Weis describes,
  though that is the work of the same person who wrote the note." It reports Or Zamir on X: "I am
  talking about what seems to be an unconditional general boolean circuit lower bound of nlog^c n".
- neoteo, 5 Dec: "This circuit bound is an implication drawn from the tensor-network statement, not the
  theorem printed in the manuscript." "On December 4, 2026, New Scientist reported that Or Zamir and Ryan
  Williams identified a Boolean-circuit consequence".
- xenospectrum, 25 Nov: "The proof thus depends on a series of preprints published by OpenAI itself";
  "Independent verification of the proof will need to confirm" (no expert quoted).
- Fortnow-Gasarch blog, newest post 16 Dec (already on record in 347): "the tight omega = 2.25 exponent
  for matrix multiplication with its hidden n(log n)^alpha Boolean circuit lower bound for element
  distinctness". Same blog, 13 Dec post "Updates Needed on the Demaine-Gasarch-Hajiaghayi book" (the
  post states an assumption for the post): "1) that everything OpenAI and Anthropic claim to have proved
  was in fact proved, and" - an assumption, not a check. Nothing newer.
- Viola blog: newest post 24 Nov (edited 26 Nov), already on record in 347; nothing newer.
Result: nothing found that confirms by independent check, disputes or retracts.

---------------------------------------------------------------------------------------------------
## T7. Barriers [by hand unless labelled]
- Gate elimination (Golovnev-Hirsch-Knop-Kulikov, ECCC TR16-119): not applicable. Section 7.3 never
  eliminates gates: Lemma 7.15 is a simulation and the whole lower bound sits in (49). The barrier
  limits a proof method, not the statement, so it neither supports nor refutes the claim. Confirmed.
- Natural proofs: the property "vol_F2(T_f) >= N (log N)^eta" is large (a random f has volume
  Omega(2^N / N), by counting networks [by hand, standard counting]). Constructivity is unclear: vol_F2
  is (T2) parity-circuit complexity, an MCSP-type quantity; brute force over networks of volume
  V = N polylog N takes time L^(polyloglog L) in the truth-table length L = 2^N (quasi-polynomial, not
  shown polynomial). And the bound is only N polylog N, so the Razborov-Rudich barrier would bite only
  if pseudorandom functions secure against 2^O(N)-time tests were computable in size N polylog N
  [from memory; this is a strong assumption]. Whether the proof of (49) passes through such a property:
  not checked (manuscript unread). Viola: "The techniques, as written, dont' seem to give a natural-proof
  test to distinguish efficient truth-tables from random" [cited, 347].
- Relativization/algebrization: concrete size bounds for an explicit function are not of the
  relativizing kind; no comment.
- Known results against the claim? None found. Upper bound for D_w: sorting networks give
  O(N log N) gates [from memory: AKS, O(n log n) comparators of O(h) gates], so eta <= 1 is forced and
  consistent. Remark 7.18's depth bound log2 N + eta log2 log2 N - O(1) is weaker than the classical
  Nechiporuk formula bound for element distinctness (formula size Omega(N^2 / log N), hence depth
  >= 2 log2 N - O(log log N)) [from memory]; not an error, just not new.
- NP: Section 7.3 says nothing about a function in NP \ P. Theorem 7.17's language is in AC0; Theorem
  7.22's r = 1 language is in AC0; the r = 3 statement is a 3-SAT lower bound at special lengths that is
  inherited from the AC0 subfamily (T4). Problem 8.7 (p. 151) [cited]: "Can geometric lower bounds on the
  volume of exact networks for Boolean truth tensors ... yield an unconditional general Boolean circuit
  size lower bound Omega(N^(1+eps)) for some fixed eps > 0 and some explicit language in NP?". 347's "no"
  stands for "NP-specific"; corrected nuance: formally the width-3 bound is a bound for general 3-SAT
  circuits at the lengths 3 M_h.
- Size of the gain: (log N)^eta for an unspecified eta > 0; Zhou gives no value [cited p. 143]. Below
  one log factor if eta < 1.

---------------------------------------------------------------------------------------------------
## Verdict (five parts)

1. Proved in this paper and followed by us:
   - Lemma 7.15 (circuit -> exact trivalent network, volume O(s + N), every finite field): followed
     completely; explicit constant 10s + 3N + 5; one unstated trivial case (dead gate outputs need a
     (1,1) closer or deletion). Checked numerically on small circuits.
   - Lemma 7.16 (selector contraction): followed completely.
   - Theorem 7.17 given (49) (Lemma 7.15 + padding + AC0 upper bound + logspace uniformity): followed
     completely.
   - Lemma 7.20 given (49) (list distinctness -> tagged permutation): followed completely; identity
     checked for h = 1, 2.
   - Theorem 7.22 given Lemma 7.20 (encoding, M = m(2h+2), promise, identity (50), linear-size encoder,
     width 3): followed completely; identity and promise checked for h = 1 (all), 2, 3 (samples).
   - Our addition: over F_2, network volume = parity-nondeterministic circuit size up to constants.
2. Imported:
   - (49) = [Ope26d, Theorem 2.2], list-distinctness volume bound over F_2. Source: OpenAI manuscript,
     24 Nov 2026, unrefereed, available (per news pages) only as a PDF inside a code repository; not
     opened; not checked. It rests (secondary report) on companion OpenAI manuscripts ([Ope26c] and at
     least one more), also unrefereed; not checked. A Lean formalization of Thm 2.2 is reported
     (secondary, Weis's self-report); not checked.
   - [Wei26] is the credited source of Theorem 7.17; its content is reproduced in Zhou's proof, so we do
     not depend on it beyond attribution; not opened.
3. Claimed beyond that (not in Section 7.3's proofs): [Wei26]'s transfers to sorting, counting distinct
   elements, graph acyclicity and witness-counting models (Zhou p. 144) [cited, not checked]; the t-copy,
   every-field form of Thm 2.2 (secondary report); [Ope26b, Cor. 1.4] Omega(N sqrt(log N)) for E^NP.
4. Meaning, as a conditional: IF (49) holds (i.e. [Ope26d, Thm 2.2] for t = 1 over F_2), THEN by the
   steps we followed completely: an explicit logspace-uniform AC0 language needs Omega(N (log N)^eta)
   fan-in-2 B2 gates at every large length; hence it is outside the hub's SIZE(c n) for every c; and
   3-SAT in Zhou's sparse-name encoding needs Omega(M (log M)^eta) gates at lengths 3 M_h. The 4n - O(log n)
   record (gate elimination) would then no longer be the best explicit bound in the general model, and
   PATHFINDING 0(d) and 5a should say "4n by gate elimination [P]; N (log N)^eta conditional on
   [Ope26d, Thm 2.2] [C]". Contrapositive: if D_w has fan-in-2 circuits of size O(N_w) for infinitely
   many w (in particular if P is contained in SIZE(O(N))), then (49) fails for every eta > 0. Nothing here
   reaches NP-hardness or N^(1+eps). Recommendation: keep 5a, reframe its headline as above (4n is the
   best verified bound, N (log N)^eta is conditional), and pause record-chasing work on "(4+eps)n by gate
   elimination" until Thm 2.2 is checked by others; that target stays meaningful as a statement about
   gate elimination, not as the record.
5. A formal check would need: definitions of bit networks, exact representation and volume (~60 lines
   Lean), Lemma 7.15 on the hub Circuit (estimate several hundred to ~1500 lines), Lemma 7.16, the
   Tag/encoding reductions (similar size each), and as the one real input the statement of
   [Ope26d, Thm 2.2] at t = 1 over F_2 (or a hypothesis carrying it). Proving Thm 2.2 itself requires the
   OpenAI manuscripts and whatever spectral-geometry library they use; size unknown to us. A conditional
   Lean theorem "(49) -> padded D_w not in SIZE(O(n))" is the realistic target, estimated 1-3 days of
   agent work.

## For the second reader (please double-check)
- The parity-circuit equivalence of vol_F2 (T2): both directions.
- The explicit constant 10s + 3N + 5 and the dead-gate remark.
- T4 nuance on width 3: a circuit for the width-3 encoding must decide all 3-CNFs at that length.
- Whether the news reports' description of [Ope26d, Thm 2.2] (t copies, every finite field) matches the
  manuscript: we did not open it.
- No concrete error was found in Section 7.3. Nothing is said here about (49) being true or false.

---------------------------------------------------------------------------------------------------
## Addendum (Fable, 2026-12-18 14:17): a sanity test of (49) through the parity-circuit equivalence
[by hand; one reader; no claim about (49)]
By the equivalence in T2, a parity-nondeterministic fan-in-2 circuit of size O(N_w) (gates plus witness
bits) for list distinctness D_w would contradict (49). Two obvious attempts, neither of which gives one:
- Guess a colliding pair (i, j) and check that words i and j are equal: size O(N_w) with two multiplexers.
  With existential nondeterminism this decides NON-distinctness. With parity it computes the number of
  colliding pairs mod 2, which is not the indicator (three equal words give 3 pairs, two disjoint
  collisions give 2).
- Use a unique witness: for a list of distinct words there is exactly one permutation that sorts it
  strictly, and none otherwise (the identity behind Zhou's Lemma 7.20). Applying a guessed permutation to
  the list costs about N_w log N_w gates through a switching network, and the switch settings of such a
  network are not unique for a given permutation, so the parity count is not controlled either.
So these attempts stop at about N log N. That is consistent with (49) and is no evidence for it. Tiny
cases (N = 4, 16) cannot distinguish N from N (log N)^eta.
