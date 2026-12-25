#!/bin/bash
# Compile one Lean file against the hub library's Lean project under fate; prints time and peak memory.
# usage: run_lean.sh FILE [MEM]      LEANPROJ = directory of the Lean project (required)
set -e
f=$(readlink -f "$1"); mem=${2:-10G}
avail=$(awk '/MemAvailable/ {print int($2/1048576)}' /proc/meminfo)
echo "MemAvailable ${avail} GB"
if [ "$avail" -lt 12 ]; then echo "less than 12 GB available; not starting" >&2; exit 2; fi
cd "${LEANPROJ:?set LEANPROJ to a pequalnp-proofs lean checkout}"
exec fate run --mem "$mem" --name s467lean -- /usr/bin/time -f 'wall %e s, max RSS %M kB' nice lake env lean "$f"
