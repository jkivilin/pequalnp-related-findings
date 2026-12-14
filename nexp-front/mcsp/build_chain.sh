#!/bin/bash
# Compile the copied hub modules in order (skipping those already compiled); log to chain.log.
W=/home/jussi/sources/pequalnp/side-project294_workdir
cd $W
while read m; do
  [ -f "$W/$m.olean" ] && continue
  s=$(date +%s)
  out=$(./build.sh mod "$m")
  rc=$(echo "$out" | tail -1)
  echo "$m: $rc, errors $(echo "$out" | grep -c 'error'), $(( $(date +%s) - s )) s" >> chain.log
  if [ "$rc" != "exit 0" ]; then echo "$out" | grep -A8 "error" | head -20 >> chain.log; echo "STOPPED at $m" >> chain.log; exit 1; fi
done < order.txt
echo "ALL DONE $(date +%H:%M)" >> chain.log
