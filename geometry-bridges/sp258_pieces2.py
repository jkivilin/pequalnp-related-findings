#!/usr/bin/env python3
"""Project 258: E3 continued (self-contained): greedy covers of [1,b]^3 by quadric pieces for larger b, and of [1,b]^m
for m = 4, 5 with b up to the size where the Minsky-Papert curve fits (b >= (2m-1)^2 is NOT reached here; see DONE.md).
Each piece is {Q > 0}, Q of degree 2, with Q <= 0 at every grid point having a zero coordinate.  Greedy; LP feasibility
(HiGHS) at every step; the counts are upper bounds on the minimum number of pieces, not the minimum."""
import itertools, sys, time
import numpy as np
from scipy.optimize import linprog
def monos(m, q): return [e for e in itertools.product(range(q + 1), repeat=m) if sum(e) <= q]
def run(m, b, q, budget):
    t0 = time.time(); grid = np.array(list(itertools.product(range(b + 1), repeat=m)), dtype=float); M = monos(m, q)
    Fm = np.stack([np.prod(grid ** np.array(e)[None, :], axis=1) for e in M], axis=1); Fm = Fm / (np.abs(Fm).max(axis=0) + 1)
    inside = np.where(grid.min(axis=1) >= 1)[0]; faces = np.where(grid.min(axis=1) == 0)[0]; Aneg = Fm[faces]; bneg = np.zeros(len(faces))
    def feas(S):
        res = linprog(np.zeros(len(M)), A_ub=np.vstack([-Fm[S], Aneg]), b_ub=np.concatenate([-np.ones(len(S)), bneg]), bounds=(None, None), method="highs")
        return res.status == 0, (res.x if res.status == 0 else None)
    unc = set(inside.tolist()); pieces = 0
    while unc:
        if time.time() - t0 > budget: return f"m = {m}, b = {b}: time budget reached with {pieces} pieces and {len(unc)} of {len(inside)} points uncovered"
        seed = min(unc, key=lambda g: (grid[g].sum(), g)); S = [seed]; ok, x = feas(S); assert ok
        order = sorted(unc - {seed}, key=lambda g: float(((grid[g] - grid[seed]) ** 2).sum()))
        for g in order:
            if x is not None and Fm[g] @ x >= 1 - 1e-9: S.append(g); continue          # already inside the current piece
            ok2, x2 = feas(S + [g])
            if ok2: S.append(g); x = x2
        unc -= set(S); pieces += 1
    return f"m = {m}, b = {b}, degree {q}: {len(inside)} points covered by {pieces} pieces ({time.time() - t0:.0f} s)"
for (m, b, q) in ((3, 12, 2), (3, 16, 2), (3, 25, 2), (4, 6, 2), (5, 4, 2)):
    print(run(m, b, q, 110), flush=True)
