#!/bin/bash
# SP466: proof-check the De Morgan refutations behind "no other class has a gap".
# Usage: run_t07_drat.sh START END K      lines START..END-1 (0-based) of out/T07_6_drat_jobs.txt ("HEX DEPTH"); results appended to out/T07_6_drat_K.log
# Environment: PY (python3), CADICAL (path to cadical), DRATTRIM (path to drat-trim). One instance at a time; CNF and proof are deleted after the check.
# Log line: HEX DEPTH cnf_sha256_prefix solver_exit verdict check_result drat_sha256_prefix seconds
cd "$(dirname "$0")/.."
PY=${PY:-python3}; CADICAL=${CADICAL:-cadical}; DRATTRIM=${DRATTRIM:-drat-trim}
START=$1; END=$2; K=$3
TMP=out/drat_tmp_$K; mkdir -p $TMP
sed -n "$((START + 1)),${END}p" out/T07_6_drat_jobs.txt | while read hex depth; do
  t0=$(date +%s)
  info=$($PY -I tools/gen_t07_cnf.py $hex $depth $TMP/i.cnf); csha=$(echo "$info" | awk '{print substr($5, 1, 16)}')
  timeout 600 $CADICAL --binary=true $TMP/i.cnf $TMP/i.drat > $TMP/solve.out 2>&1; rc=$?
  if [ $rc = 20 ]; then verdict=UNSAT
    chk=$(timeout 1200 $DRATTRIM $TMP/i.cnf $TMP/i.drat 2>&1 | grep -o "s VERIFIED\|s NOT VERIFIED" | head -1); chk=${chk:-CHECK_TIMEOUT_OR_ERROR}
    dsha=$(sha256sum $TMP/i.drat | cut -c1-16)
  elif [ $rc = 10 ]; then verdict=SAT; chk=-; dsha=-
  else verdict=SOLVER_TIMEOUT_OR_ERROR; chk=-; dsha=-; fi
  echo "$hex $depth $csha $rc $verdict $chk $dsha $(( $(date +%s) - t0 ))" >> out/T07_6_drat_$K.log
  rm -f $TMP/i.cnf $TMP/i.drat
done
rm -f $TMP/solve.out; rmdir $TMP 2>/dev/null
echo "slice $K: $(grep -c 's VERIFIED' out/T07_6_drat_$K.log) verified of $(wc -l < out/T07_6_drat_$K.log)"
