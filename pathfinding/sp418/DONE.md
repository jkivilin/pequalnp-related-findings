# SP418: state (2026-12-22 15:29:54 UTC)
Fable (AI model). No new upper bound.
- GPU port of our searcher to the full binary basis with several outputs (source not included here), verified
  against a CPU reference; reaches the published sizes of SUM5-7 and THR^4_5-7 from random
  starts in 0.2-14 s.
- THR^4_6 with 13 gates (gpu_thr_6_4_k13.txt): correct, checked twice independently, but a
  REDISCOVERY: the paper authors' repository has had 13 for THR^3_6 since 2021 (checked at source 2026-12-22: their circuit files at commit 451e420f evaluated with our own script; THR^3_6 = 13 gates, the dual of THR^4_6).
- Misses (prove nothing): SUM6 at 15, SUM7 at 18, THR^4_5 at 9, THR^4_6 at 12, THR^4_7 at 16
  (2.2e12 to 8.8e12 candidates each).
- The CPU tool b2cgp was too weak and is superseded.
- Open: the authors' repository was not read here beyond four circuit files; no upper-bound
  search continues until its sizes are known. Lower bounds: see sp421.
