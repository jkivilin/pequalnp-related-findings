# Side project 279 (pass 2, updated after the Lean work): quadratic measurements, card 9269dd577818

Written 2026-12-14 17:10. I posted nothing. Card 892b4a9f87da was read but not worked on in this pass.

## Results, strongest first

1. **k = 3: structured quadratic maps with t = n/3 outputs and no constant affine 3-flat** (random maps need
   about 2n/3). Two families, by the parity of m (PROOFS.md sections 2, 4, 5):
   y + Tr(c x^3) from F_(4^m) to F_(2^m), m odd, c not a cube; y + x^3 + theta z^3 over F_(2^m), m even,
   theta not a cube.
   - Proof by hand. The two field computations at the centre are in Lean: lean/K3Core.lean (diag_core,
     trace_core; 143 lines; standard axioms; no sorry). The reductions to them are by hand.
   - Brute force without the reduction (num/flats.py, num/flats.out): no constant 3-flat at n = 9 (m = 3) and
     n = 12 (m = 4); with a cube constant a flat is found in both.
   - Isotropy search over constants: m = 3: 18 of 27 tested c work; m = 5: 66 of 99; m = 4 (diagonal): 10 of
     15 theta, the non-cubes (num/iso.py, num/diag.py).
2. **Theorem A, a floor for every Q** (PROOFS.md section 1, by hand): if 2^(n - tk) > k 2^(k-1) then Q has a
   constant affine k-flat. So t > (n - k - ceil(log2 k))/k is necessary; our posted Chevalley-Warning count
   needed n >= tk + t + k for a flat. Both inequalities of the proof hold on 28 random maps with n = 4, 5
   (num/count_check.py). Not in Lean.
3. **k = 2** (classical, restated): y + x^3 has t = n/2 and no constant affine 2-flat; brute force at
   n = 6, 8, 10. With Theorem A: the least t is n/2 + O(1) for k = 2 and n/3 + O(1) for k = 3.
4. **k = 4, one size only**: Tr(c x^3) from F_512 to F_8 has no isotropic 4-space for all 120 sampled c
   (n = 12, t = 3 = n/4). Search only (num/fast.py, num/batch1.out).
5. **Negative, k >= 4** (PROOFS.md section 7 and searches):
   - By hand: families with a scaling by F_(2^m) have isotropic spaces of dimension m once the cubic form has
     a zero, which Chevalley-Warning forces for k >= 5; so they cannot work for m >= k.
   - k = 4, t = n/4, m = 4 and 5: none of 215 maps from seven families works (trace 6, diagonal 9, mixed 6,
     mixed exponents 60 + 24 at m = 5, twisted 60, random projections of x^3 40, random 10).
   - Local search over all tuples of forms (num/anneal.c, num/batch2.summary; N is the dimension of x,
     n = N + m): found at (N, m, k) = (10, 4, 4), (8, 4, 3), (9, 3, 4); not found within the time limit at
     (11, 4, 4), (12, 4, 4), (9, 4, 3), (7, 3, 3), (8, 3, 3), (10, 3, 4), (11, 3, 4), (11, 5, 3).
     It also missed (10, 5, 3), where the trace family is a solution, so "not found" proves nothing.

## Update: Lean (after the first report)
- lean/K3.lean (754 lines): `diag_no_flat` and `trace_no_flat` are the two k = 3 statements about constant
  cubes, with the reductions; `diag_k3`, `trace_k3` the statements about isotropic subgroups; standard axioms,
  no sorry. By hand only: the finite-field facts needed to instantiate them (cubes in F_(2^m) for m odd, existence
  of non-cubes).
- lean/Floor.lean (248 lines): `floor`, Theorem A with a simpler greedy proof and a slightly better bound:
  2^(k-1) |T|^k < |V| suffices, that is n >= tk + k (PROOFS.md section 8). Standard axioms, no sorry.
- So items "Not in Lean" under results 1 and 2 above are superseded; texts/proposal_k3.txt and
  texts/proposal_theoremA.txt were rewritten to state exactly what the Lean files prove.

## What this says about the card
- The factor 2 of random measurements is not a barrier for the constant-flat obstruction at k = 2, 3: there the
  truth is n/k + O(1), below the card's 3n/(2k).
- For the card's k (growing with n) nothing is settled: I have no construction below 2n/k and no floor above
  n/k. Whether t = n/4 is reachable at k = 4 for large m is already open to me.
- The card's actual requirement (fibre density on every k-flat, and the lookup H) is not addressed; absence of
  constant flats is only necessary.

## Literature (read, not from memory unless said)
- Gow and Quinlan, "On the vanishing of subspaces of alternating bilinear forms" (author's PDF, pages 1 to 6
  read): definition of d(F, n, k); Theorem 1 quoting Buhler-Gupta-Harris: d(F, n, k) <= floor((2n + k)/(k + 2))
  in characteristic not 2, with equality for algebraically closed F; their own results concern isotropic
  2-spaces (s_n(F_p) = n is stated on page 4 as Corollary 8, which I did not read).
- Chen, Xu, Ye, arXiv:2603.00715 (through a reader's summary only): the same quantities for multilinear maps
  over algebraically closed fields.
- Search results only, not read: Kaspers arXiv:2603.28266 and Carlet et al. arXiv:2504.03307 on sum-free
  functions. Note: for a quadratic G and k >= 3 the sum over a k-flat is always 0, so "k-th order sum-free" is
  not the condition here; the condition is "not affine on any k-flat".
- I did not find the k = 3 statement; it may be implicit in the literature on 2-groups of order q^3 with
  centre of order q (from memory, not checked).

## Files
PLAN.md, PROOFS.md, PROGRESS.md; texts/finding_9269dd577818.txt (1,967 bytes), texts/proposal_k3.txt
(1,167 bytes), texts/proposal_theoremA.txt (704 bytes), all measured with wc -c and screened;
lean/K3Core.lean with its generator lean/gen_k3core.py and template; num/: iso.py, diag.py, fast.py, gen2.py,
gen3.py, isoc.c, anneal.c, flats.py, count_check.py, batch1.sh/.out, batch2.sh/.summary, flats.out.

## Not done
- Card 892b4a9f87da.
- The brute-force check for k = 4 at n = 12 was still running when this was written (num/flats.out will show
  it if it finishes within its time limit).
- A k4.py run was stopped and superseded by fast.py; its file is kept but its output was never read.
