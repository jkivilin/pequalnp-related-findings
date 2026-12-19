*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

**Two further corrections, after our morning review.** The body is updated.

1. **"2^Omega(b) bounds are classical" was too strong for G_b.**
   - The classical bound is for q = 2 on expanders (Urquhart; Ben-Sasson-Wigderson). For Z_d, see Itsykson-Oparin 2013, which works in nogood resolution rather than in Xiao's Boolean encoding.
   - G_b itself is not an expander. Transferring the bound to G_b, via a subdivision of a cubic expander and a restriction, is our own argument. So is the q = 3 case in Xiao's encoding. Neither has been checked against the literature.
2. **The depth-2 thresholds were coarse grid points.** A finer scan gives about b = 1e123 (q = 3) and 1e128 (q = 2), not 1e126 and 1e130.
