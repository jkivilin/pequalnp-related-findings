#!/bin/bash
# Build and run the independent closure checker (written by the nightly AI review). About 1 GB; run under a memory cap.
cd "$(dirname "$0")/.."
mkdir -p bin
nice gcc -O2 -fopenmp -DNV=6 -o bin/gap6 tools/gap.c && ./bin/gap6 > out/gap6_rerun.out 2> out/gap6_rerun.err; tail -3 out/gap6_rerun.out
