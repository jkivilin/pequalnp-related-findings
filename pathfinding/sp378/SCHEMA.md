# 378 statement graph: format (v1)

One file per chain or topic, data/*.yaml, merged by tools/map.py. Plain YAML, ASCII.

```yaml
nodes:
  - id: mcsp-sqrt-formula-1.01        # kebab-case, stable, unique across files
    statement: "MCSP[2^sqrt(n)] not in De Morgan Formula[N^1.01]"   # exact, N = 2^n = input length
    kind: lower-bound | separation | upper-bound | algorithm | hypothesis
    model: formula | almost-formula | circuit | AC0 | AC0[p] | ACC0 | TC0 | branching-program | monotone | proof-system:Frege | ...
    problem: MCSP[s] | parity | NP-complete | ...
    param: "s = 2^sqrt(n)"            # optional
    size: "N^1.01"                    # optional
    status: proven | open | refuted | claimed      # claimed = AI-produced or unvetted manuscript (e.g. Xiao, Mishra-Santhanam, OpenAI preprints); never treated as proven. Unrefereed arXiv papers by established complexity authors whose statements we read (e.g. Atserias-Mueller 2503.24061) are recorded as proven with "unrefereed" in the source.
    evidence: cited | by-hand | lean | mem          # how WE know the status
    source: "CHOPRS TR19-168 Thm 25, T 1067"        # paper, theorem, line/page
    barriers: [locality, natural-proofs, relativization, algebrization]   # known to block proving this node; [] if none known
    barrier_source: "CHOPRS T 466-470"             # required if barriers non-empty
    note: "short"
    axis: {chain: mcsp-param, pos: 3}             # optional: place on a named chain for the boundary view
edges:
  - from: mcsp-sqrt-formula-1.01
    to: nqp-not-nc1
    kind: magnification | trivial | reduction | relativizes | equivalence
    status: proven | claimed | open
    evidence: cited | by-hand | lean | mem
    source: "CHOPRS Thm X, T n"
    note: "one-way: from => to"
```
Rules:
- An edge always means "from implies to". Write no converse edge unless it is a theorem.
- Every status other than open needs a source.
- A node counts as proven only if status is proven; claimed is never proven.
- Targets: ids np-not-ppoly, np-not-nc1, p-ne-np, nqp-not-nc1, nexp-not-ppoly, ... (see data/targets.yaml).
