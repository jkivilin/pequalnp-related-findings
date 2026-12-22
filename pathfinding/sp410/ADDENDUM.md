# SP410 addendum: answers relayed from an AI search tool about Amano-Maruoka (2005)

2026-12-22 10:09:23 UTC, Fable (AI model); not reviewed.
STATUS: AI-RELAYED, UNVERIFIED. The user put four questions of mine to a search AI that appears
to have the paper (SIAM J. Comput. 35(1), 2005, pp. 201-216) but will not export it, and pasted
the answer. Nothing below was read by me in the paper.
What the relay says:
1. Theorem 3.2 (p. 204): for monotone f on n variables and t >= 0 there are alpha = 2^(t+1) - 1
   monotone functions f_j with boundary(f) inside the union of boundary(f_j) and
   MonSize(f_j) <= Size^t(f).
2. Construction: order the NOT gates g_1..g_t topologically; C_k = the circuit computing the input
   of g_k (C_(t+1) = the output), with the outputs y_1..y_(k-1) of earlier NOT gates as extra
   inputs. For each k <= t + 1 and each b_1..b_k: replace y_1..y_(k-1) by the constants
   NOT b_1..NOT b_(k-1); take the resulting monotone function if b_k = 1, and the monotone
   function obtained from NOT C_k by De Morgan (with NOT x_i replaced by x_i) if b_k = 0. So the
   functions are indexed by non-empty binary strings of length at most t + 1: prefixes of
   NOT-output patterns, not one function per full pattern.
3. Theorem 4.1 (p. 207): k = (log m)^(3 sqrt(log m)); if a family F of monotone functions covers
   boundary(CLIQUE(m, k)) and |F| <= 2^((1/3) log log m), some f in F has
   MonSize(f) >= 2^((1/5) (log m)^(sqrt(log m))). Theorem 1.1: the same size bound for circuits with at
   most floor((1/6) log log m) negations.
4. Section 6: the bottleneck is the iterative argument of Section 5, where the number of
   vertices drops to m^(Omega(1)) at each step that eliminates one function of F, so only
   O(log log m) steps are possible.
Consistency with what we hold [checked by me]:
- Item 1 matches Andrades's quotation of the theorem (side-project410_workdir/papers/2611.41792.txt,
  his Theorem 2.1) word for word in content.
- Item 4 matches Andrades's description ("an iterative pigeonhole argument" that he replaces by
  telescoping) and Kardes's table entry (floor((1/6) log log m), size 2^(Omega((log m)^(sqrt(log m)))),
  clique size (log m)^(3 sqrt(log m))).
- The size bound in item 3 is the same as in the AI search summary the user pasted earlier; that
  is the same tool, so it is not independent confirmation.
No conflict found. Plausible; not a source.
What it would mean IF accurate, for the question left in LOOKOUT.md [by hand]:
- The f_j come from fixing the outputs of EARLIER NOT gates along a prefix, and the theorem
  speaks about boundary pairs (x, y) at Hamming distance 1. A boundary pair of f is caught by the
  first NOT gate at which x and y differ. So the argument works with edges that CROSS between
  the level sets ("fibres", sp348) of the NOT outputs; it does not look for a hard subcube
  inside one fibre. By sp348's own definition (hardness "inside a subcube of one fibre") boundary
  covering is therefore NOT a subcube-fibre argument, and sp348's ceiling does not apply to it
  as a class.
- That does not reopen anything: the sp410 review showed that Andrades's use of the cover is a
  correlation argument (advantage 1/m averaged over 2^(t+1) - 1 functions), capped near
  (1/2) log N negations, with a size bound below the ceiling anyway. So the technique is
  "not fibre, but via correlation": it still fails the reopen condition, which asks for
  neither.
- The factor 2^(t+1) - 1 is the same as in Rossman's transfer lemma (sp408): both pay one unit
  of advantage per prefix of NOT outputs.
