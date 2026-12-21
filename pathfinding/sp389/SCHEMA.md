# Hardness-profile chart with magnification overlay: data format (v2, extends the 387 format)

data/profile.json: {"title", "axes": {"x", "y", "band"}, "sources": {short name: full citation}, "items": [...]}. Each item:
- id: kebab-case, unique. label: short text shown on the chart and on its chip.
- kind:
  - curve: "curve" names a function of D drawn over D = 2..10 (only "1/(D-1)" is implemented).
  - region: "region": "above-curve" shades the area above the parity curve.
  - point: a mark at depth "D" (a number, or "loglog" for D about log m / log log m) and exponent "phi".
  - hline: a horizontal line at height "phi" across all depths (the height is illustrative).
  - bandpoint: a mark in the phi = 1 band at depth "D" and constant "tau" (0..0.5).
  - target: like bandpoint, but a bound one would like to have, drawn as a red ring (status open).
  - condition: a condition on a whole profile, drawn as a red dashed rule in the band (not a bound).
  - bandline2: a dotted rule across the band at "tau", from depth 3.
  - note: no geometry; listed as a chip only.
- statement: the exact claim, with quotation marks around words taken from the source.
- status: proven | open | claimed (as in the 378 schema; claimed is never proven).
- evidence: cited | by-hand | lean | computed. No "mem" in this file.
- source: starts with a short name from "sources" (or "by hand", "scope decision", "sp38x"), then line
  numbers in that paper's text extraction (see papers/SOURCE.md). chart.py checks the first word.
Size measure everywhere: number of gates (unbounded fan-in AND/OR, NOTs at inputs), as in Rossman's
paper (lines 21-23). With wire count instead, phi and the unboundedness conditions are unchanged, but
random functions and the S_2 E language sit at tau = 1 (wires >= fan-in-2 size >= 2^n/n).
The plane: x = depth D of unbounded fan-in AND/OR circuits; y = phi(D) with size 2^(m^phi(D)); the band
above y = 1 shows tau for bounds 2^(tau m). Positions of "loglog" and "log" depths are schematic.

## Added in v2 (project 389)
- kind curve: "curve" may also be "1/(D+2)" (drawn thin, from depth 3).
- kind polycondition: a magnification target in the strip below phi = 0 (polynomial sizes m^c), drawn as a
  red dashed rule over constant depths; "c" is the size exponent the hypothesis needs (1 means 1 + eps).
- "table": rows for magnification statements in other models, each with id, problem, model, hypothesis
  (the lower bound needed), conclusion (what it would give; always hypothesis => conclusion), proven (best
  proven bound for the same problem and model, or "none stated ..."), gap (as exponents, or why none can be
  stated), barrier, source.
- "table_from_thresholds": ids of entries of side-project379_workdir/data/thresholds.yaml to show as further
  rows. They are READ from that file at build time (chart.py DATA OUT THRESHOLDS.yaml), not copied;
  "table_overrides" may replace single fields of such a row.
- chart.py refuses any item or row containing "[mem]", any row with a missing field, and non-ASCII text.
- kind polyproven: a proven bound in the inset, drawn as a thin black rule; polycondition and polyproven carry
  "c" (1, 2 or 3: the tick of the inset they are drawn at) and "strip_label" (the text drawn; may use
  mathematical symbols, the only field exempt from the ASCII check).
- evidence may also be "per-review": stated by the reviewing model, not read by the author of the data.
