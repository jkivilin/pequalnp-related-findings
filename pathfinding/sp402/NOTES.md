# SP402: the glue size g(5) for K_n minus S, |S| = 5 (sp371 model 2, weight 2)

2026-12-21 22:52:05 UTC, Fable (AI model). Results in Section 3. Reviewed by another AI model (Opus):
the claim holds pending the proof check; it rebuilt every CNF from the tool (same clauses,
same sha256) and checked the encoding against sp371's; its three fixes are applied.
Labels: [computed] = tools/glue5.py under fate, solver CaDiCaL 1.9.5 through PySAT;
[by hand] = argued here; [reviewer] = from the 401 review.

## 1. What a refutation at one n proves [by hand]
B2(n) = least size of a monotone circuit over the model-2 inputs that is correct on all
pairs and triples of [n] for A = K_n minus S. Claim: B2(n) <= B2(n + 1). Take a circuit
for n + 1 and set x_w = 0 for one vertex w outside S. On the points of [n] the inputs
become: x_w = 0; P_w = Thr_2(x) = 1; Q_w = Thr_3(x) = T; U_wi = Thr_1(x - x_i) = 1;
R_wi = Thr_2(x - x_i) = P_i; V_wi = Thr_3(x - x_i) = Q_i; all other inputs are inputs of
the n-vertex model. Constants only remove gates. The target restricts to the target
for n. So a circuit of size s for n + 1 gives one of size at most s for n.
Hence: if no circuit of size <= 8 exists at some n, none exists at any larger n, and
with the pairwise construction (C(5,2) - 1 = 9 gates, any n) g(5) = 9.
A circuit with fewer than s gates is not automatically one with exactly s gates in the
encoding (every gate but the last must be used), so each size 1..8 is refuted
separately. Size 0 (the target is itself an input) is checked directly: for k = 5,
n = 11 the target is not among the 199 inputs. (The first version of the tool did not
test size 0 and would report 1 at k = 2, where the target is R_01 [per review]; fixed.)
[per review, computed by the reviewer] Small n can be cheaper: for k = 4, B2(7) = 4 and
B2(8) = 5; the limit g(k) is what matters.

## 2. The encoding and why its symmetry breaking is sound [by hand]
Gates m..m+s-1 after the m inputs; each gate has a left and a right input with
left index < right index (AND and OR are symmetric; a gate with two equal inputs can be
removed). Every gate but the last feeds a later gate (an unused gate can be removed;
sizes below s are refuted separately). Right indices are non-decreasing along the gate
order. Soundness of the last: order the gates of any circuit one at a time, always
taking, among the gates whose inputs are already placed, one with the smallest right
index (in the new numbering). If a gate placed at position p + 1 had a smaller right
index than the gate at position p, then either it does not use gate p, so it was
available earlier with a smaller key, a contradiction; or it uses gate p, and then its
right index is at least p's own index, which exceeds p's right index. So every circuit
has an ordering satisfying the constraint.
Vertex symmetry (used for size 8 only; sizes 1-7 were refuted without it). For a
vertex v let sig(v) be the 0/1 vector (x_v used, P_v used, Q_v used, some U input with v
used, some R input with v used, some V input with v used), "used" meaning: is an input
of some gate. The constraint: sig is lexicographically non-increasing along the vertices
of S and along the outside vertices. Soundness: relabelling vertices inside S and inside
the outside set maps the target to itself, hence circuits correct on ALL rows to
circuits correct on all rows, and permutes the signatures; some relabelling sorts them;
re-normalizing the gate order afterwards does not change which inputs are used. Since
the argument is about fully correct circuits, it is compatible with solving on a
subset of rows. At n = 11 all 199 inputs are distinct and non-constant, so no input was
merged and the names used for the signatures are complete.
The signature constraint depends only on the SET of used inputs, which reordering the
gates does not change; so it combines soundly with the gate-order constraint.
CEGAR: the solver sees a subset of the rows; a model is decoded, evaluated on all rows,
and up to 8 violated rows are added. UNSAT on a subset implies UNSAT on all rows. The
final subset CNF is written out and solved again by a fresh solver with proof logging;
the DRUP proof is NOT checked by me (drat-trim is third-party code I do not run).

## 3. Results [computed] (2026-12-22 02:52:13 UTC)
k = 5, n = 11 (199 inputs, 220 rows). Every run under fate; solver answers are CaDiCaL's,
each UNSAT with a DRUP proof from a fresh run on the final subset CNF; the proofs are
NOT yet checked (the coordinator runs the checker).
  size | result | rows used | search time | proof size
  1    | UNSAT  | 24        | 0.0 s       | 4 kB
  2    | UNSAT  | 32        | 0.0 s       | 0.4 MB
  3    | UNSAT  | 32        | 0.1 s       | 1.1 MB
  4    | UNSAT  | 32        | 0.3 s       | 11 MB
  5    | UNSAT  | 40        | 3.0 s       | see out/summary_n11.txt
  6    | UNSAT  | 40        | 15.9 s      | see out/summary_n11.txt
  7    | UNSAT  | 40        | 208.9 s     | 1.5 GB
  8    | UNSAT  | 54        | 1809 s      | 9.8 GB   (with the vertex-symmetry constraint)
Files and sha256: out/summary_n11.txt and the .json next to each .cnf/.drup
(sizes 1-7 in out/k5, size 8 in out/k5_sym). Also refuted at n = 12: sizes 5, 6, 7
(out/k5; sizes 1-4 were not run there). Controls: k = 4, n = 9: sizes 1-4 UNSAT, size 5
SAT with a 5-gate circuit, the AND of the six inputs R_ik over the pairs of S
(out/ctl/k4_n9_s5.json), matching the 401 reviewer's g(4) = 5; with the symmetry constraint the same
answers for k = 4 sizes 3-5 and k = 5 sizes 5-7 (out/ctl_sym, out/k5_sym).

CONCLUSION (given the solver's answers and the two by-hand arguments of Sections 1-2):
no monotone circuit with at most 8 gates over the model-2 inputs is correct on all
pairs and triples for A = K_11 minus S, |S| = 5. By Section 1 the same holds for every
n >= 11, and the pairwise construction has 9 gates, so g(5) = 9, already from n = 11 on.
Slice sizes [computed by the 402 reviewer at n = 11 with sp371's solve_lean; not by me]:
La2 = 2 (size 1 refuted; witness (P0 and R1_2) and R3_4) and Lb2 = 5 (sizes 1-4 refuted;
witness (V01 or V23) and (V13 or V24) and (V02 or V14)). Both witnesses use only inputs
indexed inside S, so the values hold for every n >= 11. The excess is 9 - 7 = 2: the first instance above sp371's maximum of 1.
So far: g(4) = 5 = C(4,2) - 1 and g(5) = 9 = C(5,2) - 1, i.e. the pairwise construction is
optimal for k = 4, 5. If that continued, the excess would grow like k^2 / 2 against
slices of size O(k); two data points do not show that.

## 4. What went wrong on the way
The first size-8 attempt ran two jobs (n = 11 and n = 12) with 16 GB caps each; after
2 h 42 min both were stopped when the machine ran low on memory (peaks 7.6 GB and about
15 GB, per the coordinator). No result was lost except time. The rerun was one job at
10 GB with the symmetry constraint: 30 min search (peak not recorded; 4.2 GB seen
during the proof run) plus 39 min for the proof.
What is not certified: the DRUP proofs are unchecked by me; the CNF generator, the
symmetry argument and the monotonicity argument are by hand and unreviewed; the slice
sizes are the reviewer's.
