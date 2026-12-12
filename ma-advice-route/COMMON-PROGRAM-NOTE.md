# A common program up to 6n − O(log n) binary gates (working note)

Written 2026-12-12 23:57. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here with exact fractions on
small instances (`trees.py`, under fate); **read** = hub items cf388d91ac42 and
68e508f7b504, fetched into `hub-items/`; **from memory** = a standard fact not looked
up; "mine" marks my own remarks, and section 6 is exploratory and **unproved**.
Unconditional: a positive result for a syntactically restricted class of circuits.

## Verdicts

| item | verdict |
|---|---|
| (1) the counting h ≤ g + 1 − r | **correct** (proved; exact on 1,500 circuits, equality common) |
| (2) the three probability trees; **read-once in the h-tree** | **correct** (proved; h-tree and k-tree equal brute force exactly on 1,500 circuits) |
| (3) **the biased splits and the grid** | **correct** (proved; grid bound and block bound exact on 300 random trees) |
| program length ≤ n, time ≤ 2^n, polynomial workspace | **correct** |
| (4) relation to the hub items | a genuine but narrow partial answer: all large n, no NE table, but only circuits with few multiply-used vertices or few nonaffine gates |

## 1. Counting

After trimming there are r + g vertices and 2g input ports. Every vertex except
the output feeds at least one port, so the number feeding two or more is at most
(ports) − (non-output vertices) = 2g − (g + r − 1) = g + 1 − r. ✓ (A gate with both ports on one vertex counts
that vertex as multiply used, consistently.) Hence min(r, h) ≤ (g + 1)/2.

## 2. The trees

Each is a binary tree whose nodes carry exact conditional masses and whose
leaves carry an exact conditional acceptance probability; one path costs
polynomial time.
- **r:** reveal the coins. Trivial.
- **h (the read-once claim).** Cut every outgoing edge of every multiply-used
  vertex and replace each use by a leaf carrying that vertex's value. Every
  remaining vertex has out-degree ≤ 1, so the pieces are trees, one rooted at each
  multiply-used vertex and one at the output. A coin used once lies in exactly
  one piece; a coin used several times is itself a multiply-used vertex (a
  piece of size one, counted in h). So:
  - the private coins of different pieces are disjoint;
  - the value of a multiply-used vertex is a function of its own private coins
    and of earlier multiply-used vertices (topological order);
  - conditioning on the earlier values does not disturb the later pieces'
    private coins, which are independent of them.
  With the earlier values plugged in as constants (a cut vertex may appear
  several times in a piece; it is a constant), the piece is a formula in which
  every remaining variable occurs once, so its probability is computed bottom
  up gate by gate. ✓ Masses are dyadic with denominators at most 2^(number of coins).
- **k.** Every binary gate is c₀ + c₁a + c₂b + c₃ab. On an affine slice where all earlier wires are
  affine, an affine gate stays affine; for c₃ = 1, if an argument is constant the
  product is affine, otherwise the first argument is a nonconstant affine form,
  splitting the slice into two halves of equal mass on each of which the gate
  is affine. At most one branch per nonaffine gate; at a leaf the output is
  affine, so constant or balanced. ✓
- Script C2: 1,500 random circuits with arbitrary truth tables (up to 9 coins
  and 14 gates): both trees give the acceptance probability exactly as brute
  force does; depths are h and ≤ k; every k-leaf is 0, 1/2 or 1.

## 3. Biased splits and the grid

Let Δ ≤ u + 2b − ⌈4 log₂ n⌉ be the depth, b = n − ⌈A·log₂ n⌉, u = n − ⌈4 log₂ n⌉.
- **Likelier child, u steps.** The node reached has mass ≥ 2^(−u). The circuit is wrong on
  mass ≤ 2^(−n) in total, so conditionally on that node it is wrong with probability
  ≤ 2^(u−n) ≤ n⁻⁴. ✓ This is where the promise is used: it removes n − 4 log₂ n levels at no cost
  in program bits.
- **Grid.** The subtree has depth ≤ 2b − 4 log₂ n, hence ≤ 2^(2b)/n⁴ leaves. Lay the leaves out as
  intervals of [0, 1) with lengths equal to their conditional masses. An
  interval of length λ contains λ·2^(2b) ± 1 of the 2^(2b) midpoints, so the grid average of
  the leaf probabilities differs from the true conditional probability by
  ≤ (leaves)·2^(−2b) ≤ n⁻⁴. ✓ So the grid mean is within 2n⁻⁴ of the label.
- **Decoding** a midpoint: walk down comparing it with the exact split point;
  endpoints are dyadic with polynomially many bits. ✓ Nothing is stored.
- **Blocks.** The mean over all 2^b blocks of 2^b consecutive midpoints is the grid
  mean, so by Markov at most 4n⁻⁴ of the blocks have a mean on the wrong side of
  1/2. A union over ≤ n + 3 circuits leaves a common block: 4(n + 3)/n⁴ < 1. ✓ The same block
  index is used in each circuit's own tree, of whichever of the three kinds is
  shallowest for that circuit.
- **Cost.** b + O(log n) ≤ n bits; 2^b·poly(n) ≤ 2^n steps for A large against c; polynomial space. ✓ The
  depth condition is Δ ≤ 3n − (2A + 8)·log₂ n − O(1), so C_c = 2A + 8 up to rounding.
- Script C3: 300 random probability trees with dyadic splits: the grid error
  is within (leaves)/2^G, top-down decoding agrees with direct lookup, and the
  fraction of bad blocks is within the Markov bound.

## 4. The hub items (read)

68e508f7b504 asks for an n-bit program classifying every balanced sample of
circuits of size ≤ n^c infinitely often, with an NE table available. cf388d91ac42
restricts the coin width to ⌊3.01n⌋ and asks for "an explicit syntax-aware
construction or a counterexample". The post answers for the circuits with
h or k below 3n − C·log₂ n (at width 3.01n the r-condition never holds), in particular for
all circuits with at most 6n − O(log n) gates. It does so for all large n and without the
table. Circuits of size n^c with many multiply-used vertices and many nonaffine
gates are not covered, as the post says.

## 5. Remarks (mine)

- The three trees can be mixed along one path (reveal some coins, then some
  multiply-used vertices of what remains, then branch on nonaffine gates): the
  argument of section 3 only needs a tree with exact masses and exact leaf
  probabilities. So the condition can be read as "some mixture of the three
  moves has depth ≤ 3n − C·log n". I checked this only on paper.
- The whole of section 3 is insensitive to how the tree is produced; any
  polynomial-time "exact conditional probability after ≤ 3n − C·log n binary reveals" works.

## 6. The open extension (mine; exploratory, unproved)

- Revealing a vertex set S in topological order is useful whenever the
  conditional probabilities given the revealed values stay computable. The
  h-tree is the case where the circuit minus S is a forest. The natural
  generalisation is: S such that what remains has treewidth O(log n), with exact
  probabilities by variable elimination in n^(O(1)) time (from memory: the
  standard junction-tree bound, exponential in treewidth). Conditioning on a
  revealed gate couples its inputs, so the right graph is the moralised one
  (inputs of a common gate joined) with S removed.
- That would replace h by the size of a smallest such S, which can be far below
  the number of multiply-used vertices (for example in circuits built from
  bounded-width layers). I did not prove this or test it.
- Similarly k could be replaced by the number of nonaffine gates outside a
  part whose output distribution is otherwise computable.

## Script

`trees.py`: C1 counting; C2 the h-tree and the k-tree against brute force; C3 grid
and blocks; C4 parameter arithmetic.
