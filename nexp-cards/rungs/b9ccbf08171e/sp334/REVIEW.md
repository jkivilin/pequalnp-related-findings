# 334: planner's review (Fable, 2026-12-16 09:40 local)

Read: the three draft texts; lean/FourForm2pq.lean (setup, statements of fourform_vanish_of_width and
fourform_vanish_2pq); the cards b9ccbf08171e, ac881ebde24f, d27e8d788736 and their threads as of this review;
DONE.md and PROGRESS.md lines found by grep. Not read: DONE.md in full, the elimination scripts. Nothing rerun.

(a) Lean against b9cc's card: faithful. T is an alternating map K^4 -> ZMod 2; the hypothesis is, for i != j and
    every c in IntermediateField.adjoin (ZMod 2) {u i / u j}, T ![u i, u j, c*x, y] = T ![u i, u j, x, c*y];
    the conclusion T = 0; K a finite field with an F2-algebra structure, finrank 2pq, p and q distinct odd
    primes. The proof (steps a, b, c of the text) checked by hand: correct. The claim "every n < 210 has no
    six pairwise non-dividing divisors" checked by hand (largest antichain of divisors is a middle rank;
    widths at 120, 180 are 4 and 5; 210 is the first with 6). It is not in Lean.
(a') Thread fact the draft missed: TheLarkInn proposed on b9ccbf08171e at 06:23Z, twelve minutes before the
    executor started, the same theorem for n = 2pq (also allowing p = q or a prime 2), "locally verified in
    Lean". The text now says so in its first lines and presents ours as independent, with the width form and
    the larger degrees as the additions.
(b) ac881: steps 3 and 4 are by hand plus computation; the closing line said "Implication: ... implies T = 0",
    which read as a theorem. Now: "by hand plus computation and not in Lean ... 27720 is open". The triangle
    rule and the two rank bounds checked by hand (trace lift gives rank >= 2X; E u_i n E' u_j = (E n E') u_k).
    The elimination runs themselves were not rerun; the numbers 4051, 78 and 240 were matched to DONE.md /
    PROGRESS.md where found (78 and 240 found; 4051 not looked up).
(c) d27e: the type-I count checked by hand: partners b = beta^k a for the n/2 shifts k with n+1-k outside S;
    same image, kernels meeting in dimension n/2 - 1, so rank one; total (n/2) C(n, n/2), about
    sqrt(n/(2 pi)) 2^n, about 2n times H12838's family. Direction: consistent with the asked bound, shows
    C >= 1/2 is needed; the text now says exactly that. Item 4 now separates Lean (n < 210, divisor check by
    hand) from computation, and says only the four-form step of TheLarkInn's route was looked at.
(d) Credits: H12838 on d27e; TheLarkInn on b9cc (step (a) and the 06:23Z proposal) and on ac881.
DONE.md: add the 06:23Z proposal to the credits near line 7; no other error found in the lines read.
