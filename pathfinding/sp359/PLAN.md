# 359: plan (Fable, 2026-12-18 14:25). A formal reduction: Zhou's (49) => list distinctness is not in SIZE(O(n))

WHAT THIS IS. A conditional Lean theorem. Its hypothesis is an imported, unrefereed, unverified bound
(Zhou arXiv 2611.38525v3, display (49), attributed there to an OpenAI manuscript, Theorem 2.2). The result
is a formal reduction, NOT a lower bound. Every file header, DONE.md and any text must say so.

Executor: Opus xhigh. No size or time cap: prove first, measure the time afterwards and report it in
DONE.md (start and end from date). Papers only; no third-party code or repositories. Lean: no sorry, no
native_decide, standard axioms only (propext, Classical.choice, Quot.sound), #print axioms for every main
theorem. Files in side-project359_workdir/lean/, never in the hub tree. Compile:
  export PATH="$HOME/.elan/bin:$PATH"; cd ~/sources/pequalnp/pequalnp-proofs/lean; nice lake env lean FILE
Heavy runs: fate run --mem 10G --name sp359 -- nice CMD. Write NOTES.md, PROGRESS.md, DONE.md. Post nothing.

## Read first
- side-project357_workdir/NOTES.md: T1 (exact quotes of Definitions 7.13, 7.14, Lemma 7.15, (49),
  Theorem 7.17), T2 (the construction, the count 10s + 3N + 5, the hub-specific points, the Lean sketch),
  and REVIEW.md items 1 and 3. scripts/check_sec73.py there builds these networks numerically.
- The paper for anything not quoted: side-project347_workdir/papers/arxiv_2611.38525.{txt,pdf}, Section
  7.3 from text line 8224.
- Hub definitions (read-only), pequalnp-proofs/lean/PEqualNP/Defs/CircuitLowerBounds.lean: GateOp (and,
  or, not, and the others), Gate, Circuit, Circuit.wires, Circuit.eval, Circuit.size, Circuit.Decides,
  Language, SIZE (AND/OR/NOT gates with at most two inputs). Defs/MetaComplexity.lean: FanInTwo,
  HasCircuitSize. Note the conventions: AND of no inputs is true, NOT reads its first input, a wire index
  that does not exist reads false, the output index may be out of range.
- Library grep, done by Fable on 18 Dec: no file mentions TensorNetwork, BitNetwork or "trivalent".
  Repeat the grep with other names (network, contraction, tensor, hyperedge) and reuse anything that fits.
- Board, read-only from ~/sources/pequalnp: ./og2/ogx board --search W --all for "network", "volume",
  "distinct"; record what exists.

## Definitions to write (in the file; keep them small and literal)
D1. BitNetwork over ZMod 2 with N exterior bits, following Definition 7.13: finitely many vertices, each
    with an arity and a table from bit assignments to ZMod 2; a pairing of argument positions into
    internal wires (each position in at most one pair), the remaining positions being the exterior
    positions, in bijection with Fin N. A concrete encoding is fine (for example: V : Nat, W : Nat,
    arity : Fin V -> Nat, label : (v : Fin V) -> Fin (arity v) -> Fin N (+) Fin W, with every exterior
    label used exactly once and every internal label exactly twice), but then PROVE or argue in NOTES
    that it is the paper's notion: loops and parallel wires allowed, disconnected allowed.
D2. value : (Fin N -> Bool) -> ZMod 2 := the sum over all assignments of the W internal wires of the
    product of the table entries. Trivalent: every arity <= 3. volume := V + W + N.
D3. Represents net f := for all x, value net x = if f x then 1 else 0 (the truth tensor of Definition
    7.14, entry by entry).
D4. vol f := the least volume of a trivalent network representing f, or a statement form that avoids the
    infimum: "VolLE f v := there is a trivalent network representing f with volume <= v".
D5. List distinctness D_w on N_w = 2w * 2^w bits: 2^w words of 2w bits, value true iff no two words are
    equal. Fix the bit layout explicitly and say so (word j occupies bits 2w*j .. 2w*j + 2w - 1).
D6. The padded language for all lengths, exactly as in Theorem 7.17's proof: at length N take the largest
    w with N_w <= N, apply D_w to the first N_w bits, ignore the rest. Say what happens for N < N_1.
D7. Hyp49 (eta-free form is not possible; state it as the paper does): there are a real eta > 0 and w0
    such that for all w >= w0, NOT VolLE (D_w) (floor of N_w * w^eta), i.e. vol_F2(T_{D_w}) > N_w w^eta.
    Write the statement in NOTES next to the quoted (49) and check the direction and strictness. If real
    exponents are awkward, also give the weaker-looking but sufficient form "for every c there is w0 with
    vol > c * N_w for all w >= w0" and prove Hyp49 implies it; the main theorem may use the weaker form,
    which makes the theorem stronger.

## Theorems
T1 (Lemma 7.15 on the hub type). For every n and every Circuit C with FanInTwo C (or the wider class:
    every gate reads at most two wires, any GateOp), VolLE (fun x => C.eval (List.ofFn x))
    (10 * C.size + 3 * n + 5). The constant may differ if the hub conventions cost more; give the one
    proved. Handle the hub-specific cases listed in 357 NOTES T2: missing wires read false, output index
    out of range, repeated inputs, gates with zero or one input, dead gates.
    Suggested route: induction over the gate list with an invariant "a network whose exterior positions
    are the n inputs plus one free copy position for each wire still needed", or build the network for the
    multi-output map x -> wires and then pin. Choose what proves; record the invariant in NOTES.
T2 (deterministic consequence). If VolLE fails at v for f, then f has no fan-in-2 circuit of size s with
    10 s + 3 n + 5 <= v. Immediate from T1.
T3 (padding). A circuit for the padded language at length N gives a circuit of the same size for D_w at
    length N_w (fix the ignored inputs to false: in the hub type, re-index or add nothing; say exactly
    how the size is kept, or what constant is lost).
T4 (main). Hyp49 (or its weaker form) implies: for every c, the padded language is not in
    SIZE (fun n => c * n) (use the hub's own way of writing linear size if one exists, e.g. a predicate
    for SIZE(O(n)); grep for it). State also the quantitative form: every circuit at length N has more
    than (N_w w^eta - 3N - 5)/10 gates.
T5 (optional, second file). The parity-circuit equivalence over ZMod 2, both directions, as in 357
    REVIEW item 1: from a circuit C on n + r inputs, VolLE (fun x => XOR over y of C(x, y))
    (10 s + 3 (n + r) + 5 + r) or the constant proved; from a trivalent network of volume v, a fan-in-2
    circuit on n + r inputs with r <= v and size <= c * v whose XOR over y is f. Only after T4 compiles.

## Checks that are about correctness
- Sanity instances by decide or by evaluation on tiny cases: the network built by T1 for a one-gate AND
  circuit has value equal to AND on all four inputs; a network with one internal wire and tables chosen
  so that the sum has two nonzero terms evaluates to 0 in ZMod 2 (this tests that the sum is really mod 2).
- D5 against a direct statement: D_1 on 4 bits is true exactly when the two 2-bit words differ.
- Hyp49 must not be provable or refutable trivially: show in NOTES that VolLE (D_w) v holds for some
  explicit large v (every function has a network: use T1 with any circuit, or say why), so the hypothesis
  is not vacuous in form; and that Hyp49 does not follow from a counting error such as an empty type.
- The final theorem must mention Hyp49 as a hypothesis in its statement, not as an axiom or a variable
  hidden in a section. No "axiom" declarations anywhere.

## Stop conditions (correctness only)
- If the hub Circuit conventions make T1 false as stated, give the counterexample and the corrected
  statement; do not weaken silently.
- If the literal form of (49) cannot be expressed without a choice the paper leaves open (which bit
  order, which w range), make the choice explicit and prove the theorem for it; say that the hypothesis is
  "(49) in this layout".
- A partial result is reported as partial, with the remaining goals listed; no sorry left in a file
  called final.
- No claim that list distinctness has a superlinear lower bound. The wording is always "if (49) holds".

## Deliverables
lean/Network.lean (D1-D4, T1, T2), lean/Distinct.lean (D5-D7, T3, T4), optionally lean/Parity.lean (T5);
compile logs; NOTES.md with every definition next to the paper's text; DONE.md with exact statements,
axioms, measured time, and the sentence "conditional on an unverified imported bound"; texts/note.txt of
at most 2000 bytes by wc -c, ASCII, first line "Scope: ...", every claim labelled, crediting Zhou, Weis
and the OpenAI manuscript.
