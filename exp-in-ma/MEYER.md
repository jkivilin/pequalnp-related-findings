# Meyer's collapse (cut2): what is proved and what is left

## Proved (`MeyerCore.lean`, on the merged micro-instruction machine of Library/Universal/IM)

`meyer_core2 (c : Code) (input) (T)`: the code halts within `T` steps with output `[1]`
exactly when there is a table over time (`Cert2`) with
- `pcF t`, `stF t`: program counter and state,
- `hF t k`: height of stack `k`,
- `symF t k j`: entry `j` of stack `k` counted from the bottom,

satisfying `Valid2`: the initial row is the initial configuration; from `t` to `t + 1` the
program counter, state and stack action are what `astep` gives from row `t` (the top index is
`symF t k (hF t k - 1) + 1`); heights change by the action; a push writes its symbol at the old
height; every entry below the smaller height is unchanged (`Keep`, a universal quantifier over
the position); at time `T` the machine is halted and the output stack is `[1]`.

`meyer_core` is an earlier form with a pointer after each pop instead of the stack contents.
It is proved too but is the wrong one to build on: its certificate is harder to compute.

## The route to cut2 from here

Let `L ∈ EXP`, decided by a house machine in time `2^(n^k) + k`.
1. `compileBool` (merged) gives a code `c` and `d` with `c.outputsWithin (x as numbers) (d n' + d) [bitCode (f x)]`
   (used the same way in `Cut1.lean`). So `x ∈ L ↔ ∃ C, Valid2 c (x as numbers) T C` with
   `T = d (2^(n^k) + k) + d`, by `meyer_core2` and monotonicity in `T` (a halted machine stays
   halted: `Code.outputsWithin_mono`).
2. **The certificate as a language in EXP.** `B = {(x, t, field, k, j, i) : bit i of the field of
   the real certificate at (t, k, j)}` with `t`, `j` in binary. Decide it as `ExpHierarchy.lean`
   does: pad exponentially (`expPad`), then a polynomial-time function of the padded string that
   iterates the merged string-level step `sstep` (`sstep_iter`, `cpt_sstep`) `t` times and reads
   the field off the configuration string (`haltedS_encCfg`, `stkS_encCfg` show how). New
   string functions needed: binary to unary within the padded length, height of stack `k`,
   entry `j` of stack `k`, with their polynomial-time proofs.
3. **Circuits.** `EXP ⊆ PPoly` gives a circuit for `B` at each length; the Karp–Lipton file's (../ph-collapse/KarpLipton.lean)
   `code_exists` gives a code the merged `evq` evaluates; pad queries to one length as in 76
   (`padq`).
4. **The second-level verifier.** `∃ code ∀ (t, k, j)`: read the fields at `t`, `t + 1` (the
   successor in binary is checked, not computed: the universal block supplies both and the
   check passes vacuously when they are not successors) through `evq`, bit by bit, and check
   the conditions of `Valid2` for the fixed program. Program counter, state and symbols are
   bounded by constants of the code, so they can be unary; times, heights and positions are
   binary words of polynomial length. In the Words calculus: `bRel cpt_evq`, a range over the
   bit index to assemble a word, word equality (`wSame`), lexicographic comparison (72's `ltB`).
5. **The two directions.** If `x ∈ L`: the honest circuit passes. If the check passes for some
   code: the values `evq` gives define a `Cert2` (any function is a certificate) that is valid,
   so the run accepts. No property of the code is needed for this direction.

Sizes, my estimate: step 2 about 500 lines, step 4 about 600, steps 3 and 5 about 300.

## A point to decide before step 4

`Valid2` quantifies over all stacks `k` and all `t < T`; the instruction tables of the fixed
code make `astep` a finite case split. Writing the verifier for an arbitrary `Code` needs the
program as data (as in ../template-in-p/TemplateInP.lean); writing it for a fixed code by recursion
on the program list in Lean (as the merged `wRule` does for rule lists) is shorter and gives a
polynomial-time relation for each code, which is all cut2 needs.

## State after pass 3

`Meyer.lean` (it contains `MeyerCore.lean` and continues it) now proves steps 4 and 5 at the
level of bit oracles:

`meyer_oracle (c) (input) (hin : every input symbol ≤ 1) (W)`:
`c.outputsWithin input (2^W - 1) [1] ↔ ∃ β, ∀ t j u, |t| = W → |j| = W + |input| + 2 → ChkInit ∧ ChkStep ∧ ChkFinal`.

- `β f t k j i` is bit `i` of field `f` (0 program counter, 1 state, 2 height, 3 stack entry)
  at the time word `t`, stack `k`, position word `j`. Times and positions are binary words
  (`num`, `binW`, `succW`, `pred0`); program counter, state and symbols are small numbers read
  as the count of true bits among the first `bnd c + 1` (`sv`); heights are words (`wv`).
- `ChkInit`, `ChkStep`, `ChkFinal` are the conditions of `Valid2` on words. They use only:
  equality of words, `succW`, `pred0`, the test `num w = 0`, and `astep` on small numbers.
- `chk_sound`: if all checks pass, `certOf β` is a valid certificate. Nothing is assumed of `β`.
- `chk_complete`: the oracle `βof (realC2 c input)` of the real run passes all checks
  (`run_bound`: small values are at most `bnd c`; `height_bound`: heights are at most
  `|input| + t`).

## What is left for cut2 (machines only)

- **M1, the check is polynomial-time.** With `β f t k j i := evq (code, Q x f t k j i)` for a
  query word `Q`, the conjunction `ChkInit ∧ ChkStep ∧ ChkFinal` is a polynomial-time relation
  of `(x, code ++ t ++ j ++ u)`, for the fixed code `c`. In the Words calculus: `sv` is a
  count over a range (`wRange`), `wv` a `bMap`, `succW` and `pred0` from the number of leading
  ones or zeros, `astep` by recursion on the program list as the merged `wRule` does.
- **M2, the real oracle has circuits.** The language of queries `Q x f t k j i` whose bit in
  `βof (realC2 c x)` is true is in EXP: pad exponentially, then a polynomial-time function that
  runs a simulator of the fixed code for `num t` steps and reads the field. I suggest a
  simulator written in the Words calculus on its own encoding (stacks as lists of unary
  numbers), not the merged `sstep`, whose string encodings I have not read in detail. Then
  `EXP ⊆ PPoly`, 76's `code_exists`, and padding of the queries to one length.
- **M3, assembly.** `x ∈ L ↔ c.outputsWithin (x as numbers) (2^W - 1) [1]` for `W` a
  polynomial in `|x|` (as in `Cut1.lean`, with `Code.outputsWithin_mono`), then
  `meyer_oracle`, then the two blocks in the `Alt 2` form (76's `alt2`).

My estimates: M1 about 450 lines, M2 about 550, M3 about 200.
