# Project 372 notes: the imported volume bound (49) at its source

Sources (all OpenAI, dated November 24, 2026, unrefereed; PDFs in papers/, provenance in
SOURCE.md, sha256 re-checked today; text by pdftotext, line numbers of papers/*.txt):
  [M] "The matrix multiplication exponent is nine fourths"            = Zhou's [Ope26d]
  [E] "Euclidean geometry in the asymptotic spectrum of tensors"      = [M]'s reference [42]
  [C] "Circuit lower bounds for Hamiltonian cycle and the permanent"  = [M]'s reference [43]
Labels: [cited] = read today at the lines given; [by hand] = my argument, not checked by anyone
else; [computed] = tools/check_tag.py; [357]/[359] = our earlier projects; [mem] = from memory.
Permission: the user's direct yes in my session (2026-12-19) to read these PDFs and the
openai/math repository. Nothing from the repository was built or run.

## Q1. Does Zhou's (49) follow from Theorem 2.2 as stated? Yes, as one instance. [cited + by hand]
[M] 291: "Fix a finite field k." [M] 297-306: "A bit tensor of arity u is a function
{0,1}^u -> k. In a tensor network each vertex carries such a table. A wire pairs two argument
positions, and each unpaired position is a named exterior bit. For a fixed setting of the
exterior bits, multiply the vertex entries and sum over all settings of the internal wires ...
A network is trivalent if each vertex has arity at most three. Its size counts the vertices and
exterior bits. Its volume counts the vertices and all wires, including the exterior wires."
[M] 322-327: "For w >= 1, let D_w be the zero-one tensor for a list of 2^w words of 2w bits
each. Its value is one exactly when the words are pairwise distinct. It has n_w = 2w 2^w
exterior bits. The tensor D_w^(x)t tests distinctness separately within each of t
independently specified lists. The network may connect vertices across lists. Let vol_k denote
minimum trivalent volume over k."
[M] 329-332: "Theorem 2.2 (Volume of list distinctness). There is a constant sigma > 0,
depending only on k, such that for all sufficiently large w and every integer 1 <= t <= 2^w,
vol_k(D_w^(x)t) > t n_w w^sigma. (2.2)"
Zhou's (49) [357 NOTES T1, quoted there from his p. 143]: over the binary field there is
eta > 0 such that for every sufficiently large w, vol_F2(T_{D_w}) > N_w w^eta, N_w = 2w 2^w;
his Definition 7.13: vol_K = minimum of vertices + internal wires + exterior wires over
trivalent bit networks with tables in a finite field K.
Comparison: same tensors (zero-one table of list distinctness, one leg per input bit), same
networks (bit legs, arbitrary tables in k, arity <= 3, sum over internal wires), same count
(vertices plus all wires). So (49) is Theorem 2.2 at k = F_2, t = 1, eta = sigma(F_2), with the
same strict inequality and the same "sufficiently large w". Theorem 2.2 says more: every
finite field, and uniformly for batches of up to 2^w lists. Zhou also allows "loops, parallel
wires and disconnected networks" explicitly; [M] 2.1 does not say so in words; [C] 2944-2948
does for the same notion. I treat this as the same definition; it could only make Zhou's
minimum smaller, i.e. his statement stronger, if [M] meant to exclude them.
359's Lean Hyp49 [359 Distinct.lean 176-181]: exists eta > 0 and w0 with
N_w w^eta < v for every volume v of an exact trivalent F_2 network for D_w, w >= w0. This is
(49) with "sufficiently large" as an explicit w0. So: Theorem 2.2 ==> (49) <==> Hyp49.

## Q2. Section 4 of [M], step by step
### 4.1 The reduction: self-contained [by hand, in full; computed for h = 1, 2]
[M] 573-598. h = w - 1, N = 2^h. Tag(h, h) ([E] 1608-1612, Definition 8.1): records
(j_i, x_i) and payloads y_j; value one iff i -> j_i is a permutation and x_i = y_{j_i}.
- Test 1: words (0, j_i, 0^(h+1)) and (1, j, 0^(h+1)), all of length 2h + 2 = 2w; pairwise
  distinct iff the tags are a permutation. Correct.
- Test 2: words (j_i, 0, x_i, 0); at address j the reserve word (j, 1, 0^h, 0) with weight +1
  or the comparison word (j, 0, y_j, 0) with weight -1. Lengths 2h + 2. If the tags are a
  permutation pi, the first N words are distinct, reserve words collide with nothing, and
  the comparison word at j collides exactly when x_{pi^(-1)(j)} = y_j. So D_w of the selected
  list is the product over j of [reserve chosen, or comparison chosen and no collision], and
  the signed sum over selections is the product over j of (1 - [no collision at j]) =
  prod_j [x_{pi^(-1)(j)} = y_j]. Over the integers, hence in every characteristic. Correct.
- Tag = Test1 * (signed sum of Test 2): when the tags are not a permutation Test 1 is 0.
- For t lists: D_w^(x)t is a product over lists, so the signed sum over all selector bits of
  all lists factors into the product of the per-list sums. So one realization of D_w^(x)t of
  volume V, used twice, gives Tag(h, h)^(x)t with volume 2V + O(tNh) (copying tags, a summed
  selector bit per address, pins), also when the realization shares work among lists. Correct.
[computed] tools/check_tag.py: the identity holds on all 2^6 inputs for h = 1 and all 2^24
inputs for h = 2 (ALL OK, 52 s); word lengths asserted.
### 4.2 Fields without ports [logic followed; imports named]
"Ports" [E] 2819-2828, Definition 11.1: a field has ports if some family of regular graphs of
bounded degree and unbounded order satisfies V(x) <= gamma E_G(x) for every assignment into a
spectral space over the field; "This property depends only on the characteristic". Neither
[M] nor [E] nor [C] says, in what I read, which characteristics have ports; all three treat
both cases.
Lemma 4.1 ([M] 607-611): no ports; a trivalent topology that realizes, for every permutation
in the support of a distribution, the r wires from inputs to assigned outputs, each input
having a uniform destination among q >= 2 outputs, has size Omega(r sqrt(log q)).
Proof structure ([M] 612-644), with what each step uses:
 (i) r E_mu d <= m E_alpha d for any placement: "Monotonicity and additivity of prices"
     - the price calculus of [E]/[M] Section 3. NOT read by me beyond the abstract of [E].
 (ii) a subclass of spectral spaces without ports, closed under finite l2 products:
     [C] 1164-1167, Theorem 6.1 (Product theorem): "Let C be a nonempty isometry-invariant
     class of Hadamard spaces, closed under positive rescaling, closed convex subspaces and
     pointed ultralimits. If C has no ports, it contains a nonempty subclass with those same
     properties and no ports that is also closed under finite l2 products." Statement read;
     proof ([C] 1168-1560) not read.
 (iii) convexity and compactness of the set K of normalized squared-distance tables: from
     products, rescaling and ultralimits. Follows from (ii) as stated [by hand].
 (iv) H_nu(Y | X) <= C(1 + beta_nu): [C] 1128-1135, Corollary 5.2 (Pair laws on a graph):
     "suppose that E_mu(f) <= beta E_alpha(f) for every placement f in every member of a class
     of Hadamard spaces without ports ... if the undirected support of alpha has at most d
     neighbors at each vertex, d >= 2, then H_mu(Y | X) <= C'(1 + beta) log d." Statement and
     its short proof read; it rests on [C] Theorem 5.1 (an entropy inequality for random
     walks), not read.
 (v) every pair has nu-mass <= 2/(rq), so H_nu(Y | X) >= log2(q/2); hence beta_nu >= c log q.
     Elementary [by hand: checked].
 (vi) bilinear minimax over K and the laws nu <= 2 mu: standard (both sets convex compact).
 (vii) conclusion E_mu d >= (1/2) sqrt(c log q), E_alpha d <= 1, so m >= c' r sqrt(log q).
     [by hand: follows from (i), (vi) and Cauchy-Schwarz.]
Application ([M] 645-649): pin the tags of each list to a uniform permutation; r = tNh payload
bits, q = N destinations each. 2V + O(tNh) >= c tNh sqrt(h); with n_w = 4N(h + 1) this is
(2.2) for any sigma < 1/2. Arithmetic checked [by hand].
One point I could not close from what I read: Lemma 4.1 is stated for "wires" realized by
"some choice of vertex tables"; that the pinned Tag network is such a realization is clear
(pinning changes tables, not topology), but that the price inequality (i) applies to the
field-valued tables of a network needs the definitions of [E], which I did not read.
### 4.3 Finite fields with ports [arithmetic followed; two imports]
Imports. [E] 3699-3708, Proposition 14.1: "Let the finite field have ports ... There is an
a in (0, 1) ... Fix J >= 2. For every sufficiently large h, put N = 2^h, let N <= m <= N^J, and
let G be a normalized trivalent network of size at most m with e open bits. There is a
positive integer d with log2 d = O((log h)^2) and an exact network for G^(x)d of size
O(d(m/h^a + e polylog h)) whose gates are trivalent except for calls to Tag(h, h). The size
charges every incident bit wire, including those at calls." Statement read; proof not.
[C] 2958-2960, Theorem 12.1 (Exact batches): "Fix a finite field F of characteristic chi.
There are constants sigma, delta > 0 such that, for all sufficiently large n and every
1 <= k <= 2^(n^sigma), every trivalent bit network over F realizing the batch (U*_n)^(x)k has
volume greater than k n^(1+delta)." Standing assumption of that part, [C] 2890: "Fix a
characteristic chi admitting ports". U*_n ([C] 2902-2911): the signed count of accepting
paths of a universal multitape machine with n^100 steps per branch, "a clocked universal
GapP function", as a tensor with n bit indices. Statement read; of the proof ([C] 3382 on) I
read the first page: it supposes a batch network of volume <= k n^(1+delta), stores its
description in the input, and lets an evaluator count assignments modulo p; it uses [C]
Theorem 14.1 (two public clocks) and the port compression of [C] Section 13 with [E].
Arithmetic of [M] 665-712 [by hand]: b > max(2, 2/xi), sigma < min(a/4, b delta/4, 1/4).
A realization of D_w^(x)t of volume <= t n_w w^sigma gives t tagged tests in size
O(tN h^(1+sigma)) (4.1). In the descent network replace each batch of t tests: each full
batch has 3tNh incident bits, so the trivalent size is O(h^sigma S + tN h^(1+sigma)). With
l = ceil(h^b) and j = N^2 copies of U*_l, the size per exterior bit obeys
x' <= C'(h^(-a+sigma) x + h^sigma (log h)^C + tN h^(1+sigma)/(d j l)); the last fraction is
O(h^(1+sigma-b)) because j >= N^2, t <= 2N; so x' <= h^(-a/2) x + h^(2 sigma). After a fixed
number of steps x = O(h^(2 sigma)); the sizes stay in [N, N^4]; log2 j = (2 + o(1)) h <= l^xi;
the final volume O(j l h^(2 sigma)) is o(j l^(1+delta)) since 2 sigma < b delta / 2.
Contradiction with Theorem 12.1. Each inequality checked; I found no error in the arithmetic.
Not checked: that the descent output with tests replaced is still exact ("the replacement
stays exact under every contraction of the surrounding wires"): true for any exact
realization of the full product tensor [by hand], given Proposition 14.1 as stated.
### What is self-contained and what is imported
Self-contained in [M] Section 4: the reduction 4.1; the counting in Lemma 4.1 steps (v)-(vii);
the iteration in 4.3. Imported: the price calculus and spectral spaces ([E], [M] Sec. 3);
[C] Theorem 6.1 and Corollary 5.2 (via [C] Theorem 5.1) for the no-ports case; [E] Proposition
14.1 and [C] Theorem 12.1 (via [C] Theorem 14.1 and Section 13) for the ports case.
Further imports, named and not followed: [C] Theorem 5.1; [C] Theorem 14.1; [E] Theorem 12.1
and the port identities; everything behind "prices".

## Q3. Verdict on the chain of 357/359
- 359's theorem (Hyp49 ==> padded list distinctness is not in SIZE(c n), Lean) and 357's
  reading stand unchanged; their hypothesis is now identified: Hyp49 <==> (49) <== [M]
  Theorem 2.2 at k = F_2, t = 1. Direction: Theorem 2.2 ==> (49) ==> the circuit bound.
  Never the converse.
- Theorem 2.2 is proved in [M] by a short reduction (checked) and a case distinction on
  whether characteristic 2 has ports; which case holds is not stated in what I read. In each
  case the proof stands on statements of the companion manuscripts:
    no ports : price calculus [E]; [C] Thm 6.1; [C] Cor. 5.2 (and Thm 5.1).
    ports    : [E] Prop. 14.1; [C] Thm 12.1 (and Thm 14.1, Section 13).
  Status of each: statement read; proof not checked by us; all three manuscripts unrefereed.
  So the chain is "conditional on unrefereed manuscripts", now on five named statements
  instead of one, and (49) itself is not the deepest of them.
- Does [C] Theorem 12.1 give a Boolean consequence by 357's route? In characteristic 2, if it
  admits ports: yes [by hand]. With F = F_2 and k = 1 the tensor U*_n mod 2 is the truth
  tensor of the Boolean function g_n(x) = parity of the signed path count; Zhou's Lemma 7.15
  (our Lean form in 359: a circuit of size s gives volume <= 9s + 2n + 4) turns
  vol_F2 > n^(1+delta) into circuit size > (n^(1+delta) - 2n - 4)/9 for g_n, a universal
  parity-counting function with clock n^100, so a function in parity-P. Strength: exponent
  1 + delta, against N (log N)^eta for (49); but for a function in parity-P, not known to be
  in NP or P, and only if characteristic 2 has ports. By 357's equivalence it is also a bound
  for parity-nondeterministic circuits. For odd characteristic the tensor is not zero-one and
  Lemma 7.15 does not apply as it stands. Direction: [C] Thm 12.1 (F_2) ==> that bound; the
  hypothesis "characteristic 2 has ports" is open as far as I read. In the other case
  (no ports) the same manuscript [C] gives its arithmetic bounds by Part I instead, and (49)
  comes with any sigma < 1/2.
- What this does not touch: P vs NP or NP vs P/poly. [C]'s main theorem is an arithmetic
  circuit bound exp(c (log N)^2 / (log log N)^2) for Hamiltonian cycle and the permanent
  ([C] abstract), i.e. a VP != VNP-type claim; PATHFINDING section 3 already records that such
  a claim, if true, gives no Boolean statement about NP.

## Side note for the ETH memory (not chased)
[M] 5935-5936, reference [17]: "Claude (Anthropic). A 2^o(n) time algorithm for 3-SAT. Hexagon
preprint 2610.00577v1, October 27, 2026. https://hexagonmath.org/2610.00577v1."

## Paragraph for PATHFINDING 5a (for the coordinator)
- The imported bound (49) is Theorem 2.2 of the OpenAI manuscript "The matrix multiplication
  exponent is nine fourths" (24 Nov 2026, unrefereed) at k = F_2, t = 1 (372, read at source
  with the user's permission). Its proof: a reduction to tagged-permutation tensors (checked
  by hand and exhaustively for h = 1, 2) and two cases by whether the characteristic "has
  ports" (not decided in the texts read). Without ports it uses the price calculus, a
  product theorem and an entropy bound of the companion manuscripts; with ports it uses a
  descent proposition and an "exact batch" bound vol > k n^(1+delta) for a universal
  signed-counting tensor, which over F_2 would itself give circuit size n^(1+delta)/9 for a
  parity-P function. All imports: statements read, proofs not checked. 357/359 stay
  conditional on unrefereed manuscripts; no bearing on NP.
