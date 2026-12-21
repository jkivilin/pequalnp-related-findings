# SP387: the hardness-profile chart

2026-12-21 12:37:40 UTC, Fable (AI model); reviewed by another AI model (Opus), fixes applied 2026-12-21 12:42:11 UTC. A picture of known landmarks; no new result, as
expected in advance.

## What was built
- data/profile.json: 12 landmarks (curves, points, lines, notes) with statement, status,
  evidence and source; "sources" maps short names to full citations. Format: SCHEMA.md
  (a small new schema for curves and regions, in the spirit of the 378 one: status proven
  / open / claimed, evidence cited / by-hand / lean / computed; no "mem" allowed).
- tools/chart.py + tools/chart_template.html: builds one self-contained page,
  page/profile.html (about 17 kB; the only outside request is the same font link as the 378
  page, with a system fallback). chart.py checks the data (kinds, status, evidence, sources
  present, ranges, ASCII) and refuses to write on a violation: "12 landmarks, 0 check
  problems".
- Style follows side-project378_workdir/tools/page_template.html: same type, colours,
  chips and bottom detail panel, hash links, Escape to close, keyboard focus on marks, and
  the export hook. Rendered in headless Chrome at 1200 px and 420 px and looked at: no
  overlapping labels at 1200 px; at 420 px the chart scrolls sideways (as the 378 rows do).
- Nothing in side-project378_workdir or pnp-tools was touched.

## The plane
x = depth D of unbounded fan-in AND/OR circuits; y = phi(D) where the size is 2^(m^phi(D));
a strip above phi = 1 shows tau for bounds 2^(tau m). The columns "log m / log log m" and
"log m (NC1)" are schematic.

## Landmarks and where each comes from
1. Parity, phi = 1/(D-1), tight [cited, Ros 28-30 and 45-47]: lower bound 2^Omega(n^(1/d)) at
   depth d+1 (Hastad) and upper bound n 2^O(n^(1/d)). Parity polynomial-size once
   D - 1 >= log n / log log n [by hand from that upper bound].
2. Depth 3: best explicit bound 2^Omega(sqrt n) [cited, GKW 108-110], which is the parity
   curve's value at D = 3; random functions Theta(2^(n/2)) [cited, GKW 108-109]. Open
   problem: any exp(omega(n^(1/(d-1)))) bound at depth d for an explicit function is "a
   well-known and major open problem" [cited, RST 274-276 (Rossman, Servedio, Tan)]. Three arXiv searches found
   no newer explicit depth-3 bound for unrestricted circuits.
3. Valiant [cited, GKW 535-541 Theorem 2.1(1), and 147-165]: linear-size log-depth
   circuits become OR of 2^(delta n / log log n) ANDs of ORs of fan-in n^eps; so depth-3
   size 2^(omega(n / log log n)) rules them out. On the chart: depth 3, top strip, tau
   arbitrarily small.
4. NC1 condition [cited, RSWf 2559-2568]: one fixed delta at every depth gives E^NP not in
   NC1; in profile terms phi(D) D unbounded [ours, sp385 LEMMA, reviewed]. Drawn as a red
   horizontal line at an arbitrary height.
5. Tree route [cited, HLZ 289-291; profile reading ours]: usable hardness is only in the
   top strip, with tau_D D unbounded.
6. Random functions and S_2 E [by hand + cited]: tau = 1/2 at every depth >= 3, not 1,
   FOR GATE COUNT ONLY; with wire count both sit at tau = 1 (wires >= fan-in-2 size >=
   2^n/n), and at depth 2 tau can reach 1 even for gates (parity's CNF, GKW 104-106).
   A depth-D circuit with s unbounded fan-in gates is a fan-in-2 circuit of size at most
   s(s + 2n), so fan-in-2 complexity 2^n/n forces about 2^(n/2)/sqrt(n) gates; and at
   depth 3, Theta(2^(n/2)) gates suffice for random functions [GKW]. The S_2 E language of
   the J. ACM paper has that complexity "on every input length" [J 9-10]. (The task text
   said tau about 1 at every depth; for gate count with unbounded fan-in the ceiling is
   1/2. In sp385's LEMMA "0 < tau_D <= 1" is therefore loose but not wrong.)
   E^NP and below: nothing above the parity curve found in the sources read [by hand].
7. AC0[p]: a different class; not drawn, and no number asserted for it.

## Limits
A schematic: the axes beyond D = 10 are not to scale; constants inside Omega() are ignored,
so "on the curve" means the same exponent, not the same bound. Statements are quoted from
the papers' introductions and theorem statements; no proof was checked. The by-hand items
are 1 (polynomial-size depth), 6 and the two notes.

## After the review (2026-12-21 12:42:11 UTC)
Size is now defined on the page and in SCHEMA.md as number of gates (Ros 21-23), with the
wire-count remark. The tree-route line and the NC1 line are drawn as red dashed
"conditions" (heights arbitrary, said so), and Valiant's threshold as a red ring "target"
with status open; the NC1 item says "suffices", not an equivalence, and stops at depth 10.
The strip's shading starts at depth 3. A chip for depth-3 circuits with small bottom
fan-in was added (GKW 110-113, names as printed there). The limits paragraph is on the
page under "How to read it". HRST renamed RST. chart.py now also checks that each source
starts with a known short name and range-checks the lines; the template skips missing
ids. The E^NP note cites Korten's survey (S 1084-1093) instead of our own plan.
