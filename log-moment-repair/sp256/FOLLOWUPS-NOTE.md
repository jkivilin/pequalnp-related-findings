# Follow-ups to the maintainer questions of 2026-12-13 (working note)

Written 2026-12-13 15:32. Nothing was posted. **exact** = computed here in exact
arithmetic (scripts in this folder, self-contained, `python3 -I` under
fate); **proved** = short argument given here, not machine-checked;
**solver** = verdict of HiGHS (through scipy), not independently certified.

| gap | result |
|---|---|
| (a) end-to-end trace of the corrected template, D = 2, n = 2, q = 16 | **done**: the programmed circuit replays every answer in all 120 runs (exact) |
| (b) case B, L = 7: reachable nonzero multiples of 16 | ±48, ±64: **impossible** (proved, exact identity). ±32: infeasible (solver). ±16: **undecided** (see the Addendum for the last runs) |
| (c) slice family at k = 16: is the minimum repair ≤ 16? | **no**: it is ≥ 28 (proved). New bounds 28 ≤ minimum ≤ 60 (was 12 and 124) |

## 1. (a) The trace (`trace.py`, passed on the first run)

Toy instance (the post fixes D, n, q; the rest is my choice, stated in the
script):
- 256 sites (x, y) ∈ GF(16)², one GF(16) symbol each (1024 configuration bits);
- outer map c_ab = Σ x^a·y^b·s_xy, a, b ∈ {0, 1}: four output symbols, used as 16 programmed bits:
  a flag and n² = 4 tapes of 3 bits;
- circuit: flag AND [x is not a listed tape], on 3-bit tapes; blank template = all
  zero, so the blank circuit is 0 everywhere.
- Two simplifications: I use all 4 bits of each output symbol (the post
  takes one functional per symbol), and a site is free only if none of
  its bits was read (the per-site decoder of the post is not modelled).

Game: an adaptive prober reads configuration bits and queries up to 4
tapes; every answer is the blank one. The free sites are then programmed
so that the flag is 1 and the listed tapes are the queried ones, and the
same prober is **replayed against the programmed circuit**.
- 40 random adaptive probers (next action = hash of the transcript; up to
  904 probes; between 5 and 86 free sites left): transcripts identical.
- 40 adversarial probers that read every bit outside a 65-site set
  containing the largest zero set of a combination (31 sites): identical.
- 40 at the toy threshold (32 free sites = that zero set plus one): identical.
- Control: free set = the 31-site zero set: programming fails, as it must.
- In every successful run the programmed circuit is 0 exactly on the
  queried tapes and 1 on all others, so it has at most n² = 4 exceptional tapes.
- Note: at this size 32 free sites always suffice; the post's bound (> 1/4 of
  256) is the general one. Random probers that left fewer than 32 free
  sites still happened to leave a set of full rank; that is not guaranteed.

## 2. (b) Case B, L = 7, t = 4, row = labels {1,2} of both sides (index 16)

Planted table: 64 ones among the 128 row addresses.
- **An exact identity** (`caseb_relation.py`): on every side-0 address,
  2·[type e_1][8,9] + 3·[type v_2][8,9] = 2[1,8,9] + [2,8,9] − [3,8,9] − [4,8,9] + [6,8,9]. The right side is a combination of side-0
  moments of degree 3, which vanish for the difference of two tables with
  equal moments of degree ≤ 4. So **shift = −(2/3)·c(e_1)**, where c(e_1) is the change of the
  count on the 105 addresses of type e_1 with bits 8, 9 set (52 planted zeros, 53 ones).
  A 0/1 table has −53 ≤ c(e_1) ≤ 52, so |shift| ≤ 35: **±48 and ±64 are unreachable** (proved).
- **Solver runs** (`caseb_reach.py`: 9122 binary variables, 3064 moment
  equations plus the row equation; 150 s per shift): ±32, ±48, ±64 reported
  infeasible; +16 and −16 hit the time limit.
- A variant minimising the number of changed entries (`caseb_reach_min.py`,
  420 s): +16 still undecided.
- So the reachable set is contained in {±16, ±32} (proved), is contained in {±16} if the
  solver's two infeasibility verdicts are right, and **whether ±16 is
  reached by a 0/1 table is still open**. A 1500 s run for +16 was started;
  its outcome is appended below when it ends.

## 3. (c) Slice family, k = 16 (t = 4, j = 3, r = 5, q = 4) (`slice16.py`, first run)

- **Lower bound 28 (proved).** For any repair, f = (signed change) + Σ s(y_i)·e_(y_i) has every
  moment of degree ≤ 4 over Z equal to zero. Extended by zero outside Z it is a
  nonzero function on the 16-cube with all moments of degree ≤ 4 vanishing, so it
  has at least 2^5 = 32 nonzeros (induction on the number of coordinates:
  split on one coordinate; either one half vanishes, or the halves
  cancel and each has ≥ 2^t nonzeros, or their sum is nonzero with ≥ 2^(t+1)). At most 4
  of them are the y_i. So every repair has ≥ 28 flips, above the budget 16.
  (The support bound is confirmed exhaustively for k ≤ 4, t ≤ 2 with values in {−1, 0, 1}.)
- Project 94 had 3q = 12 here; the bound max(3q, 2^(t+1) − q) is better whenever q < 2^(t−1), i.e. at k = 12, 14, 16, 20.
- **Upper bound 60 (exact).** Minimising the number of flips on the
  sub-domain where only the first m free coordinates may be nonzero:
  60 flips for m = 3 and m = 4, proved optimal there, moments re-checked in
  integers, no y_i flipped. For m = 5 the solver stopped at 60 with lower
  bound 39; for m = 6, 7 it found nothing useful in 80 s.
- So **28 ≤ minimum ≤ 60**; the exact value is open. The question asked,
  whether it is ≤ 16, is settled: no.

## Addendum (2026-12-13 15:57): the last runs for (b)

- `caseb_reach_min.py`, 420 s per shift: +16 and −16 both hit the time limit.
- `caseb_reach.py`, 1500 s, shift +16: time limit, no table found and no
  infeasibility verdict.
- **Final state of (b):** ±48, ±64 impossible (proved); ±32 infeasible
  (solver); **±16 undecided**. HiGHS on the full 9122-variable model does
  not settle it within 25 minutes. Deciding it needs either a
  hand-built table or a certificate of a new kind (an identity like the
  one above only excludes shifts through a count bound, and ±16 passes
  that bound).
