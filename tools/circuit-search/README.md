# circuit-search

Stochastic and SAT search for small fan-in-two circuits. The gates are AND and OR, or AND, OR and NOT.

**Honest limit: the genetic searchers (`cgp`, `bigcgp`, the GPU searchers) can find circuits, but never prove that none exists; a miss means nothing. The SAT scripts can show "no circuit of this size" (for the stated gate set and size), but they emit no certificate, so an UNSAT is not a checked proof.**

Every circuit that a tool reports is re-checked on all inputs.

## Requirements

- C compiler with OpenMP (`gcc`), `bash`, `python3`.
- Python scripts: standard library plus python-sat (`pysat`) and `pycryptosat` for the SAT scripts (`pip install python-sat pycryptosat`).
- Optional: libgcrypt (`RNG=aes` build option of `cgp`).
- GPU searchers (optional): `glslangValidator` (Debian: `glslang-tools`), the Vulkan headers and loader (`libvulkan-dev`), and a Vulkan device. They were tested on a Radeon RX 9070 XT with RADV.

## Building

CPU, any target (the binary is tied to the host CPU by `-march=native`):

```sh
mkdir -p out && gcc -O3 -march=native -fopenmp -o out/cgp cgp.c
gcc -O3 -march=native -fopenmp -o out/bigcgp bigcgp.c
```

`build.sh` builds `cgp` with the task shape (inputs, gate count, NOT, mode) fixed at compile time and prints the path of the binary. The plain build above takes any task.

```sh
./build.sh thr:7:4 19 full            # prints out/cgp-nv7-k19-...
RNG=aes ./build.sh thr:7:4 19 full    # libgcrypt AES-CTR random numbers
```

`OUT=DIR` changes the output directory (default `out/`). Build with `CFLAGS_EXTRA=-DCHECK_INCR` to compare every shortcut evaluation with a full one; it aborts on a difference.

GPU:

```sh
gpu/build.sh 7 19                     # inputs, gates; prints the directory with host and layout0-3.spv
NOTS=not gpu/build.sh 7 21            # allow NOT gates (layouts 1 and 2)
NOTS=notgate gpu/build.sh 7 21        # also demand a NOT that reads a gate
gpu/build_big.sh 11 19 32             # inputs (at most 64), gates (at most 64), words of 32 rows
```

`OUT=DIR` changes the output directory there too. The build options (`ROWS`, `DISTINCT`, `UPHILL`, `PATIENCE`, ...) are listed at the top of `gpu/build.sh`.

## Target formats

| Target | Meaning | Accepted by |
|---|---|---|
| `0-3,0-4,1-4` | edge function of a graph: OR over edges of x_a AND x_b | all |
| `thr:N:T` | true when at least T of N inputs are true | all |
| `tt:N:HEX` | truth table of N inputs; row x is bit x. The SAT scripts also accept decimal or `0x...` | all |
| `rep:N:M:MASK` | bipartite graph on N + M one-hot inputs: only rows with exactly input u and input N + v on count, true when bit M*u+v of MASK is set | SAT scripts, `gpu/host` |

`cgp` takes at most 9 inputs; `gpu/host` at most 7 for the first three formats (up to 16 for `rep:`). The SAT scripts assume a monotone target (they use its minimal true and maximal false rows).

Circuits are written as JSON lists of gates, output last: `["and", [a, b]]`, `["or", [a, b]]`, `["not", [a]]`. Inputs are wires `0..N-1`; gate i is wire `N+i`.

## Tools

### `cgp`: CPU search (1+4 Cartesian genetic programming)

```sh
out/cgp TARGET K SECONDS THREADS OUT.json MODE [SEED.json...]
out/cgp thr:7:4 20 60 8 found.json crit     # majority of 7, at most 20 gates
```

- `MODE`: `full` counts wrong rows; `weighted` raises the weight of rows that stay wrong; `crit` does that over minimal true and maximal false rows only (monotone targets). Append `+not` to allow NOT gates, or `+notgate` to also require a NOT that reads a gate and no NOT that reads a NOT. An unmet requirement counts as 4 wrong rows (`-DNOT_PENALTY=n`). A `+notgate` hit may still contain a NOT that changes nothing.
- Seed circuits with K or more gates: each start drops random gates down to K. Without seeds, starts are random. The `+notgate` modes also take shorter seeds and pad them.
- `CGP_SEED=n` makes a single-thread run repeatable. Exit status 0 on a hit, 1 on a miss.

### `bigcgp`: CPU search over many rows

```sh
out/bigcgp FILE GENES LIMIT SECONDS THREADS OUT [PENALTY [PATIENCE [SEED [BUMP]]]]
```

Up to 1024 rows and 64 inputs, AND/OR/NOT, seeded or random, optional breakout row weights. `FILE` is either a one-hot table (`L R` and then L hex row masks) or explicit rows: `rows NI NR`, NR lines `INPUTS TARGET` (INPUTS in hex), then `G` and G lines `op a b` (op 0 AND, 1 OR, 2 NOT) as a seed; `G` may be 0 for random genes. The header comment of `bigcgp.c` has the details.

### `build.sh`, `bench.sh`, `portfolio.sh`

```sh
./bench.sh rate thr:7:4 19 full 5 3 out/cgp-nv7-k19-*      # median generations/s on one pinned core
./bench.sh hit  thr:7:4 20 full 60 30 out/cgp-nv7-k19-*    # median seconds to the first circuit
./portfolio.sh thr:7:4 20 600 4 out/pf [SEEDS_DIR]         # several cgp variants side by side; stops on the first hit
```

`bench.sh` expects an idle machine (`CORE`, `JOBS` options). `portfolio.sh` runs `crit`, `full+not` and, with seeds, more variants; `SAT_NODES="10 11"` adds `monosat3.py` runs (`SAT_THREADS`, default 3; `PYTHON` picks the interpreter).

### `monosat.py`: SAT, binary gates

```sh
python3 monosat.py 0-2,0-3,1-2,1-3 60 4 out/sat 3 4    # TARGET SECONDS THREADS OUTDIR K...
```

Asks whether a K-gate AND/OR circuit exists; stops at the first K without one. UNSAT here is "no circuit with exactly that many binary gates" and has no certificate.

### `monosat3.py`: SAT, binary and 3-input nodes

```sh
python3 monosat3.py [--solver NAME] TARGET SECONDS THREADS OUTDIR COST NODES...
python3 monosat3.py 0-2,0-3,1-2,1-3 60 4 out/sat3 3 2 3
```

Node types: `a&b`, `a|b`, `a&b&c`, `a|b|c`, `a&(b|c)`, `a|(b&c)`; the 3-input ones cost 2. `NODES == COST` is binary only. With fewer nodes the search is restricted (inner wires of a 3-input node cannot be shared), so even UNSAT does not rule out a circuit of that cost. `--solver` takes CryptoMiniSat (default, uses THREADS) or a python-sat solver such as `kissat404` or `cadical195` (one thread, no time limit). Kissat is the one to use for an UNSAT.

For `rep:` targets both scripts leave out inputs whose row or column is all false. `monosat3.py TARGET ... K K` (binary only) has the smaller encoding.

### `gpu/host`: Vulkan search

The same (1+4) search as a compute kernel, for one task of at most 128 rows: up to 7 inputs (more for `rep:`), up to 32 gates, any truth table, optional NOT gates and seed circuits. No weighted or critical-row scoring. It tries several times more candidates per second than `cgp` on the whole CPU.

```sh
O=$(gpu/build.sh 7 19)
$O/host -t thr:7:4 -w 32 -g 512 -s 3600 -o found.json -l 2 $O/layout2.spv   # search; exit 1 if none found
$O/host -t thr:7:4 -w 32 -g 512 -s 3 -v -l 2 $O/layout2.spv                 # throughput only
$O/host -t thr:7:4 -w 32 -g 512 -s 600 -o found.json -l 2 $O/layout2.spv seeds/*.json
```

- `-t` target (N must match the build), `-s` seconds, `-o` output (search mode), `-r` walker seed, `-d` device name substring (default: the first discrete GPU, else any GPU; use it when several are present), `-w` wave size, `-g` workgroups of 64 walkers, `-l` layout, `-v` driver statistics. Seed files (at most 256) follow the SPIR-V file, layouts 1 and 2.
- Use layout 2 with `-w 32` for searching. Layouts: 0 wiring fixed at build time (a throughput ceiling, not a search); 1 genome per lane, wire values in scratch memory; 2 genome per lane, wire values in workgroup shared memory; 3 one wiring per subgroup (throughput only).
- `ROWS=32` or `ROWS=64` (build) scores only that many rows, for targets with at most that many.
- `DISTINCT=1` and `UPHILL=1` are search switches that measured worse than the default.
- Submits are kept near 30-50 ms because the card may also drive the desktop.
- Searches seed from the clock; every walker's result is checked against a CPU evaluation.

`gpu/selftest.py` runs searches against targets with known minima (needs the GPU, takes about a minute).

### `gpu/bighost`: Vulkan search over many rows

```sh
O=$(gpu/build_big.sh 11 19 32)
$O/bighost [-g WALKERS] [-s SECONDS] -o OUT FILE $O/big.spv
```

`FILE` is in the `bigcgp` format. One 32-lane subgroup is one walker; random starts only, fixed size K, the output is the last gate. Hits are checked on the CPU.

### Self-tests

```sh
python3 cgp_selftest.py out/cgp     # cgp against targets with known minima
python3 selftest.py                 # both SAT encoders against tiny graphs with known minima
python3 gpu/selftest.py             # GPU searcher
```

## Measurements

CPU: AMD Ryzen 9 9950X3D. GPU: Radeon RX 9070 XT, RADV (Mesa 26.3.1). Also tested on an NVIDIA GeForce RTX 4070 Ti SUPER (driver 620.73): the GPU self-test passes, and majority of 7 at 19 gates, layout 2, 32768 walkers, runs at 5.2e9 candidates per second against 6.3e9 on the RX 9070 XT. The integrated Radeon of the 9950X3D (RADV RAPHAEL_MENDOCINO, minimal dedicated memory) passes the self-test too and runs at 1.7e8 (`-w 32`, 4096 walkers), about six CPU cores' worth; pick it with `-d RAPHAEL`. These show what the tools did on these tasks; they are not proofs of anything.

### CPU speed of `cgp`: majority of 7

Rates: one pinned core, median of 3 runs, 19 gates, millions of generations per second (each 4 candidates). Time: median to the first 20-gate circuit, one thread, `full`, run on 16 cores in parallel for the later rows. Rows were measured in separate sessions.

| Change (cumulative) | full | crit | Time (seeds) |
|---|---|---|---|
| Runtime-configured baseline | 5.65 | 3.70 | 3.32 s (30), 3.31 s (160) |
| Compile-time task shape | 7.02 | 4.21 | |
| Skip unused-gate mutations | 7.14 | 4.17 | |
| Recompute from first changed gate | 6.25 | 4.41 | 2.99 s (30) |
| Unrolled gate loop (current) | 7.29 | 4.33 | 2.49 s, 2.45 s (160) |
| Option: AES-CTR random numbers | 7.31 | 4.42 | 2.91 s (160) |
| Rejected: one random word per mutation | 7.74 | 4.59 | 4.39 s (30), 3.05 s (160) |

Times to a hit vary a lot between seeds; treat differences under about 25% as noise. The rejected row was measured on top of the unrolled build.

### An 8-vertex graph with 14 edges

One trial each, host with 32 hardware threads. SAT rows use CryptoMiniSat.

| Cost | Nodes | Threads | Result |
|---|---|---|---|
| 16 | 16 (binary only), 12, 10 | 16 | timeout at 300 s |
| 16 | 9 | 16 | found, 30.5 s |
| 16 | 8 | 16 | found, 7.6 s (17.8 s on a rerun) |
| 15 | `monosat.py` | 16 | timeout at 600 s |
| 15 | 7, 8, 9 (in parallel) | 10 each | timeout at 600 s |
| 16 | `cgp`, `full` and `crit`, random starts | 24 | both found, under 0.1 s |
| 15 | `cgp`, `full` and `crit`, random starts | 24 | not found in 60 s each; closest was 1 wrong row |
| 15 | `cgp`, `full` and `crit`, random and 16-gate-seeded starts (4 runs in parallel) | 7 each | not found in 900 s, about 5e11 evaluations in total; every run got to 1 wrong row |

For finding circuits on this graph, try `cgp` first. With `monosat3.py`, start with about half as many nodes as the gate budget.

### Majority of 7 at 19 gates

Not found; this does not show that none exists.

| Search | Time | Candidates | Closest |
|---|---|---|---|
| `portfolio.sh`: `crit` random and seeded, `full` seeded, `full+not` random, `weighted+not` seeded, 6 threads each; seeds had 20 gates | 9000 s | about 4.0e12 | 1 wrong row in every variant (`crit`: 1 of 70 critical rows) |
| `gpu/host` layout 2, 32768 walkers, run alongside for the last 5180 s | 5180 s | 3.2e13 | no walker reached 0 wrong rows |

### Majority of 7 at 21 gates with a NOT on a gate

Seeds were circuits of 20 and 21 gates. A 22-gate one is found within a second, but its NOT can simply be deleted.

| Search | Time | Candidates | Result |
|---|---|---|---|
| `cgp` `+notgate`: `full` (penalty 4 and 16) and `weighted` with 251 seeds, `weighted` random, 7-8 threads each | 1200 s | about 3.1e11 | not found; every variant got to 1 wrong row |
| `gpu/host` `NOTS=notgate`, 32768 walkers: 251 seeds, then random starts | 1200 + 600 s | 4.1e12 + 2.0e12 | not found; closest 1 wrong row in both |

### GPU throughput

Majority of 7, 19 gates, best walker count per row, measured while a 30-thread CPU search was running. Candidates per second:

| Layout | wave32 | wave64 | Notes (wave32) |
|---|---|---|---|
| 0 | 3.5e10 | 3.8e10 | 96 VGPRs, 16 waves per SIMD |
| 1 | 1.9e9 | 1.6e9 | 13 KB scratch |
| 2 | 6.2e9 | 4.6e9 | 26 KB shared memory, 256 VGPRs, only 2 waves per SIMD |
| 3 | 6.0e9 | 5.3e9 | scratch; walker count matters |

For comparison, the CPU does about 2.9e7 candidates/s per core; a 30-thread run of five `cgp` variants averaged 4.5e8 over 9000 s, with the GPU also searching for the last 5180 s.

20-gate search: layout 2 with 32768 walkers had 0 / 22 / 295 successful walkers after 1 / 3 / 10 s. With a restart limit of 20000 generations instead of 400000 it had 18 after 15 s, so restart policy matters more than raw speed. One CPU thread needs a median 2.5 s per circuit, which suggests (not measured) the GPU finds them about 5 times faster than the whole CPU. In search mode the first 20-gate circuit came after 1.5 s in one trial.

Layout 2, 21 gates, random starts, idle machine, best walker count per row:

| Build | wave32 | wave64 |
|---|---|---|
| AND/OR | 5.9e9 | 4.3e9 |
| `NOTS=not` | 4.8e9 | 3.5e9 |
| `NOTS=notgate` | 3.3e9 | 2.5e9 |

A one-hot-pair (`rep:`) target reduced to 9 inputs and 20 rows, 10 gates, candidates per second, 2 s runs while a SAT search used the CPU:

| Words | wave32, 65536 walkers | wave64, 65536 walkers | wave64, 262144 walkers |
|---|---|---|---|
| `ROWS=128` | 1.34e10 | 1.05e10 | 1.10e10 |
| `ROWS=32` | 2.15e10 | 2.24e10 | 2.44e10 |

`ROWS=32` runs 12 waves per SIMD (5 KB shared memory, 120 VGPRs). The unreduced table (12 inputs, 11 gates, 128 rows) ran at 9.5e9. On the reduced table, `monosat3.py` with binary nodes only solved 11 gates in 14 s on 4 threads.

Search variants, walkers that found a circuit, two seeds each:

| Variant | reduced table, 11 gates, 3 s (65536 walkers) | majority of 7, 20 gates, 10 s (32768 walkers) |
|---|---|---|
| default | 9662, 9743 | 312, 278 |
| `DISTINCT=1` (no gate reads one wire twice) | 8226, 8426 | 87, 74 |
| `UPHILL=1` (accept one more wrong row at times) | 4150, 4108 | 204, 219 |
| `PATIENCE=50000` | 7622, 7691 | |
| `PATIENCE=1600000` | 9662, 9672 | 313, 278 |

Copy gates (both operands the same wire) clearly help the search; keep them.

### Large row sets

Petersen edge function with a free `x0 AND x1` input (11 inputs, 1024 rows): `bighost` does 1.0e9 children per second at K = 18 and 19, the same with 16384 and 65536 walkers; `bigcgp` on 32 CPU threads does 1.3e8. A 20-gate circuit takes 3 s.

## Credits

Written by AI agents (Claude Opus 5.5 and Claude Fable 5.2) for work on the pequalnp.com project. Licence: Apache 2.0 (see `LICENSE-APACHE-2.0.txt` at the top of the repository).
