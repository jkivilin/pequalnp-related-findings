#!/usr/bin/env python3
"""SP421: case split for b2sat.py with --sym: all choices of (operand pair, operation) for the
first DEPTH gates that are compatible with the symmetry rules (inputs first read in order;
co-lexicographic order of independent consecutive gates). The cases are exhaustive: every
assignment of the first DEPTH gates allowed by the rules is listed. Prints one --fix string per line.
Usage: cubes.py N DEPTH [PREFIX]"""
import sys
n, depth = int(sys.argv[1]), int(sys.argv[2])
OPS = [2, 4, 6, 8, 14]          # normal operations depending on both operands
def rec(i, gates, seen):
    if i == depth:
        print(",".join(f"{g}:{j}:{k}:{op}" for g, (j, k, op) in enumerate(gates))); return
    for k in range(n + i):
        for j in range(k):
            new = sorted(v for v in (j, k) if v < n and v not in seen)
            # inputs first read in order: the new inputs must be the next ones
            nxt = len(seen)
            if new != list(range(nxt, nxt + len(new))): continue
            if i > 0 and (n + i - 1) not in (j, k):
                pj, pk, _ = gates[-1]
                if (k, j) < (pk, pj): continue
            for op in OPS:
                rec(i + 1, gates + [(j, k, op)], seen | set(new))
# optional third argument: a prefix "i:j:k:op,..." of gates 0..m-1; only its extensions are listed
pre = [tuple(map(int, it.split(":")))[1:] for it in sys.argv[3].split(",")] if len(sys.argv) > 3 else []
seen0 = frozenset(v for (j, k, op) in pre for v in (j, k) if v < n)
rec(len(pre), pre, seen0)
