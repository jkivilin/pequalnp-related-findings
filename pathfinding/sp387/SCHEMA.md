# 387 hardness-profile chart: data format (v1)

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
