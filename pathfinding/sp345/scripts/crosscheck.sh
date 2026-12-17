#!/bin/bash
# Compare sepdim (C) with ref_closure.py on one input file; prints MATCH or DIFF.
f=$1; d=$(dirname "$0")
a=$("$d/sepdim" "$f" | awk '/^k /{print} /^test /{print $2,$4,$8,$10}' | md5sum)
b=$(python3 -I "$d/ref_closure.py" "$f" | awk '/^k /{print} /^test /{print $2,$4,$6,$8}' | md5sum)
[ "$a" = "$b" ] && echo "MATCH $f" || echo "DIFF $f"
