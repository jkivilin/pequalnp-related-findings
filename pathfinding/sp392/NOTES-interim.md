# SP392: Pich's candidate for a nonlocalizable lower bound (interim)

2026-12-21 14:41:56 UTC, Fable (AI model); not reviewed. INTERIM: items 1, 2 and most of 4 of the task could
not be done, because the paper the candidate rests on was not obtained (papers/SOURCE.md).
What follows is item 3 (the logic of "nonlocalizable"), from sources in hand, and a
precise list of what the missing paper has to supply. Nothing is proved here.

## 0. The candidate, verbatim [cited]
P2 272-280 (Pich, arXiv 2212.09285): "I believe that Barrington-Straubing [3] lower bound
for Omega(n log log n)-size formulas of constant-depth with parity gates can be used to
show the hardness of MCSP[n^c, 2n^c] for Omega(n log log n)-size formulas of constant-depth
with parity gates at the bottom. Since MCSP[n^c, 2n^c] is computable by AC0-XOR[O(N)] with
local oracles, if we could make the lower bound work for circuits instead of formulas, it
would give us an example of a concrete nonlocalizable lower bound."
[3] = Barrington and Straubing, "Superlinear lower bounds for bounded-width branching
programs", JCSS 1995 (P2 1503-1504). A belief and a conditional, not a result.

## 1. The argument of Barrington-Straubing: NOT DONE
I do not have the paper, so I cannot say which property of the hard function it uses or
where log log n comes from. I will not reconstruct it from memory.
Related and in hand, first page only: Alon-Maass, whose abstract says its method "supplies
lower bounds on the length of arbitrary (not necessarily input oblivious) branching
programs for several natural symmetric" functions, by Ramsey-type arguments on the order
in which inputs are read. Whether Barrington-Straubing uses that lemma is not checked.

## 2. Which version of MCSP has the property: NOT DONE
Depends on item 1. The candidate itself names the gap problem MCSP[n^c, 2n^c] (accept
truth tables of circuit complexity at most n^c, reject those above 2n^c), N = 2^n.

## 3. What "nonlocalizable" means here: the logic, one way at a time
Statements involved:
 (U) [cited as Pich states it; the nearest statement I have read is T 1500-1504,
     Proposition 39, A1_O, which is for MKtP[n^c, 2n^c] and size N^1.01: "computed by
     circuits with N^1.01 gates ... the output gate is an AND gate of fan-in O(N), at the
     middle layer are oracle gates of fan-in poly(n), and at the bottom layer are XOR
     gates"] MCSP[n^c, 2n^c] has AC0-XOR circuits of size O(N) with local oracle gates.
     Where Pich's O(N) for MCSP comes from I have not located; [to check].
 (L_formula) [believed by Pich, unproved] MCSP[n^c, 2n^c] needs Omega(N log log N)-size
     constant-depth formulas with parity gates at the bottom.
 (L_circuit) [hypothetical] the same bound for constant-depth CIRCUITS with parity gates
     at the bottom.
Implications [by hand]:
 a. (L_circuit) and (U) together imply: the lower bound of (L_circuit) does NOT extend to
    circuits with the local oracle gates of (U). Reason: with those gates the problem has
    size O(N), below N log log N. So whatever proves (L_circuit) is a nonlocalizable
    argument, for those oracle parameters. That is the whole content of "would give us an
    example of a concrete nonlocalizable lower bound": nonlocalizable BECAUSE the oracle
    upper bound contradicts the localized statement, not because of any property of the
    proof.
 b. Not implied: any separation. The magnification threshold of this frontier is
    AC0-XOR size N^1.01 (T 162-163, frontier A1: then EXP not in NC1). N log log N is below
    N^1.01, so (L_circuit) would not trigger the magnification theorem. It would be a
    nonlocalizable bound BELOW the threshold, for the frontier's own problem. That answers
    the form, not the size, of T's open problem (T 588-591), which asks for one "above the
    magnification threshold".
 c. (L_formula) alone implies nothing about locality unless there is also an oracle
    FORMULA upper bound below N log log N. The circuit of (U) shares its bottom XOR gates
    among many oracle gates; written as a formula it repeats them. [by hand, rough] With
    O(N) oracle gates of fan-in poly(n), each fed by XOR gates over up to N inputs, the
    formula has far more than N log log N leaves. So for formulas the two bounds do not
    meet, and (L_formula) may well localize. This is presumably why Pich asks for circuits.
 d. Does the Barrington-Straubing argument itself tolerate small-fan-in oracle gates, and
    at what budget? NOT DONE (needs the paper). By (a), if it tolerated the oracles of (U)
    it could not extend to circuits; so the two questions of the task (item 3 and item 4)
    are linked: a proof of (L_circuit) must fail on oracle gates of fan-in poly(n) above
    shared XOR gates.

## 4. Formula to circuit: where it breaks
NOT DONE in the sense asked (the step inside the proof). What can be said without the
paper [by hand]: bounded-width branching programs and formulas read each input once per
leaf or per step, so their size counts input ACCESSES; a circuit can reuse a computed
XOR at no cost. Any length argument that charges for accesses to inputs gives nothing
for circuits unless it is turned into a bound on wires or gates. Pich's remark that
"several other lower bounds ... work only for computational models of nearly linear
size" (P2 277-279) points at the same family.

## 5. What is needed to continue
The Barrington-Straubing paper (JCSS 50 (1995) 374-381). With it: item 1 exactly; then
whether the property it needs survives for a gap version of MCSP; then item 3d.
Also to locate: the source of "AC0-XOR[O(N)] with local oracles" for MCSP[n^c, 2n^c].

## 6. Plain summary
Nothing was proved and the main question was not reached. Established: what the paper is,
that I could not get it, and the exact logical role the candidate would play (3a-3c):
a nonlocalizable bound below the magnification threshold, by contradiction with a known
oracle upper bound, and only for circuits.
