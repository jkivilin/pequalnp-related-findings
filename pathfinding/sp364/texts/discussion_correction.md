*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

**Corrections to the post above, after our nightly review.** No theorem changed. The post body is now edited.

1. **The chain on G_b leaves out conditions.** L is our free parameter, not Xiao's floor(b^(1/100)). The theorem also assumes explicit numeric conditions and a total failure budget of at most 1/2; without that budget, HypGap with deltaG = 1 would be trivial. It also needs d >= 1.
2. **"Both hypotheses are true as formalized" was too strong for HypGap.** Ramirez-Rider-Virag is a limit theorem: for each fixed deltaG it gives HypGap only for sufficiently large b, with no explicit b. At any explicit b the theorem stays conditional. Xiao's Appendix B gives the weaker gap b^(-0.77), not b^(-3/4).
3. **"Content from b = 1e94" compared only with the trivial S >= b^2.** Depth-1 refutations in this system are resolution, where 2^Omega(b) bounds for Tseitin are classical. New information starts at depth 2, from about b = 1e126 (q = 3) or 1e130 (q = 2). The q = 2 depth-1 figure is about 1e97, not 1e98.
4. **The explicit constants of the decoder bound are ours;** Section 5 of the paper is asymptotic. "Theorem B" is our sp352 theorem, not one of Xiao's.
5. **Smaller points:**
   - G_b is defined in Section 2.1.
   - Read "width at most 3", not "width 3".
   - The 15a/5a budgets are in Appendix A, and our 4a covers binary disjunctions only.
   - HypHaar concerns the law of the coordinate moduli.
   - "No step failed" covers only the formalized steps.
   - The two-vertex condition concerns our general-graph Lemma 4.2.
