# Review of 369 (Opus high reader, 2026-12-19, 4 min)

S1 and S2 hold. The bound, NOT count, readings, quotes and curve.py output were checked. Fixes applied in texts/note.txt (the earlier version is texts/note.pre-review.txt); errata for NOTES/DONE:
1. The seed bound is Cavalar-Kumar-Rossman 2022, which is published. The unrefereed parts are Kardes Lemmas 2.1 and 3.1 and Thm 3.2; the derivation also uses Lemma 3.1.
2. In the DONE route list:
   - "beyond AC0[p]-Frege": AC0[p]-Frege lower bounds are claimed by Xiao 2612.22450 and are unrefereed.
   - "unbounded depth: nothing known" is too broad. Cutting Planes has exponential lower bounds (Pudlak 1997); say "Frege-type systems".
3. The meta-complexity reopen condition is already met in form (Oliveira-Pich-Santhanam). Reword to "a lower bound that meets or exceeds that model's magnification threshold".
4. S1 quantifiers: for every constant c, size > n^(D+c) for infinitely many n; add "hence NP not in P/poly"; "converse is not implied".
5. 348 6a assumes 2^r <= n+1; r(D) can exceed that, but the ceiling still holds.
6. Rossman 2015 (depth O(log n), (1/2 - eps) log n NOT gates) is a second, non-subcube method. It does not reopen the route.
7. 5e wording: what is open at D = 2 is whether a band costs more than a slice by a factor growing with n.
8. Minor: the 2nD term is loose (4n^2 + 2n suffices); curve.py tests the D = 2^c row only at powers of two.
