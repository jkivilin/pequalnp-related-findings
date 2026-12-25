#!/bin/bash
# SP470: after the long tri5_d5 solve, proof-check an UNSAT answer as its own fate job (20G cap) once MemAvailable >= 24 GB;
# retry every 30 min for up to 6 h, otherwise report UNCHECKED. drat-trim cap: CAP seconds (default 28800).
W=$(cd "$(dirname "$0")/.." && pwd)
PY=${PY:-python3}; CAP=${CAP:-28800}
J=$W/out/k5/long/tri5_d5.solve.json
until [ -f "$J" ]; do sleep 30; done
grep -q '"result": "UNSAT"' "$J" || { echo "solve result not UNSAT; no check"; exit 0; }
for i in $(seq 0 12); do
  kb=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
  if [ "$kb" -ge $((24 * 1048576)) ]; then
    echo "check start $(date -u) MemAvailable ${kb} kB"
    fate run --mem 20G --name s470drat -- nice "$PY" -I "$W/tools/k5long.py" check tri5_d5 "$CAP"
    echo "check exit $? $(date -u)"; exit 0
  fi
  echo "MemAvailable ${kb} kB < 24 GB at $(date -u)"
  [ "$i" -lt 12 ] && sleep 1800
done
echo "UNCHECKED: MemAvailable stayed below 24 GB for 6 h"
