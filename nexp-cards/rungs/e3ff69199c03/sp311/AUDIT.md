# 311: audit of the Anthropic statement file (MainResults.lean, as listed in Appendix E of its paper) against our use

Read 2026-12-14 from the local copy of the paper (dl/litsearch-pvsnp-crypto/anthropic-formal-math/eth/paper.txt,
the listing is "exactly the file that was checked" according to the paper). I read the statement and its
comments, no proof. Our side: `SP311.tseitin_count` (lean/Tseitin.lean).

| MainTheorem asks (as printed) | our formula | status |
|---|---|---|
| `1 ≤ k` | k = 3 | ok |
| `IsKCNF k φ`: "(∀ C ∈ φ, C.length ≤ k) ∧ φ.Nodup" | every clause has at most 3 literals; the list is deduplicated | ok, both proved in Lean |
| `2 ≤ φ.length` | one tautology clause per variable, all different | ok as soon as r + g >= 2 (not stated in Lean) |
| `4 ≤ n` | n = r + g variables | ok as soon as r + g >= 4 (not stated in Lean) |
| `AllOccur φ`: "∀ i : Fin n, ∃ C ∈ φ, ∃ l ∈ C, l.1 = i" | the tautology clauses | ok, proved in Lean |
| literals `Fin n × Bool`, a clause satisfied if "∃ l ∈ C, a l.1 = l.2" | literals `ℕ × Bool` with a proved bound l.1 < n, same satisfaction rule | same meaning; the conversion to `Fin n` is not written |
| `numSat φ`: number of a : Fin n → Bool satisfying all clauses | `Fintype.card` of the same set; equals the number of accepting inputs | ok, proved in Lean |
| time `timeMin C k φ.length n` = floor(2^(C min{k m/sqrt(lg m), k^2 n lg lg n/sqrt(lg n)})), lg = log base 2 | m <= 4g + 1 + (r + g) | see the point below |
| input word `encInput k φ`; output `binary n (numSat φ)` | not produced by a machine here | this is P2 |

Points that matter.
1. The clause bound and unused inputs. Our m is at most 5g + r + 1 because of the r + g tautologies. If the
   circuit has many unused inputs (r far above g) this m is not O(g). The fix is on our side: restrict to the
   used inputs first (at most 2g of them, since each gate reads at most two wires) and multiply the count by
   2^(number of unused inputs). Then m <= 7g + 1 and the exponent is C * 3 * (7g+1)/sqrt(lg(7g+1)), which is
   o(n) for g = o(n sqrt(log n)). Added later (311b): `SP311.tseitin_fin` removes this dependence by renaming
   the occurring variables, with at most 4g + 1 clauses whatever r is; the restriction is no longer needed.
2. The thresholds m >= 2 and n >= 4 are promises of the statement ("Nothing is said about any other input
   word"); they hold for every circuit with at least four wires.
3. Machine model. Time is counted in steps of Mathlib's `Turing.FinTM2` through `TM2ComputableAux` and
   `TM2OutputsInTime`, the structures the hub's Defs use. The paper itself notes: "one step runs the
   machine's program as far as its next goto or halt".
4. What the statement file does not give us: a machine that takes a circuit. The word `encInput 3 φ` has to
   be written by a machine of ours (polynomial time), and composed with theirs; that is P2 of REPORT.md.
5. Trust. The paper says of its own development: "at the time of writing no person is known to have checked
   it; its constant is not explicit." The constant C being inexplicit does not matter for a 2^(o(n)) use.
No mismatch found between the statement and the direct route's use, apart from point 1, which is ours to fix.
