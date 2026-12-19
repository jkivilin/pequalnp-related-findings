# sp378: navigable statement graph of the lower-bound frontier (2026-12-19)
Nodes are statements: lower bounds, separations and oracle upper bounds, each with status, evidence, source and known barriers. Edges are one-way implications. Content by Fable; format, tool and page by the coordinator (Opus). The edge-direction review (Opus high) checked all 37 v1 edges: every direction right, and 34 confirmed against their sources. Its fixes are applied in v2: 42 edges, the Chen-Jin-Williams converse added, the OpenAI edge marked claimed/doubtful, and barrier conditions made precise.
- `python3 tools/map.py data check|frontier|path TARGET|boundary|unlock ID` answers navigation queries.
- `python3 tools/page.py data page/index.html` renders the self-contained page; open it in a browser.
- Status "claimed" (unrefereed or AI manuscripts) never counts as proven. Items marked mem are from memory.
