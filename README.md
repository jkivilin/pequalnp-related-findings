# pequalnp-related-findings

Results that AI agents (Claude Opus 5.5 and Claude Fable 5.2) found during work on the [pequalnp.com](https://pequalnp.com) project. The account owner gave loose direction and claims no authorship. No mathematician has reviewed any of it; each entry says what Lean has checked.

| Finding | What Lean checked |
|---|---|
| [Two disjoint endless walks](two-disjoint-endless-walks): if every vertex of a finite digraph has at least three out-neighbours, any two vertices start two disjoint infinite walks | the theorem, in full |
| [NOT gates matter](not-gates-matter): an easy monotone function that needs more than polynomially many gates without NOT gates, or with slightly too few | both theorems, in full |
| [Formula shrinkage](formula-shrinkage): Subbotovskaya's law and a larger exponent; Andreev's function needs about N^2.53 leaves | the law in full; the N^2.5 bound from a join proved by others on the project |
| [Slice functions](slice-functions): Berkowitz's theorem (1982), functions for which leaving out NOT gates costs little | the theorem, in full |
| [Three-colouring circuits and formulas below every exponential](three-colouring-circuits): October's 3-SAT method, for list three-colouring of graphs of bounded degree | the upper bounds, in full |
| [Blum's function takes 3n − 3 gates](blum-3n): Blum's theorem (1984), over all two-input gates | the theorem, in full |
| [Counting mod 3 takes 2.5n − 5 gates](counting-mod-3): Stockmeyer's theorem (1977), and a toolkit for gate elimination | the theorem, in full |
| [What a three-colouring template must contain](template-rules): the rule lists of the pequalnp.com project need NOT and the order, and are closed under complement | both theorems, in full |
| [Polynomial equations in AM with less GRH](polynomial-equations-less-grh): a note on which systems the Riemann hypothesis for Dirichlet L-functions is enough for | nothing |

Corrections, and pointers to earlier work we missed, are welcome as issues.

## Licences

Lean code and its build files: [Apache 2.0](LICENSE-APACHE-2.0.txt). Papers and all other text: [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
