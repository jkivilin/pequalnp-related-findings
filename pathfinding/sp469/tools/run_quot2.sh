# usage: run_quot.sh TIMEOUT V P F [MAXSOL [K]]
cd "$(dirname "$0")/.."
o=out/quot2_V$2_K${6:-7}_P$3_F$4.out
timeout $1 ./bin/quot2 $2 $3 $4 ${5:-1} ${6:-7} > $o 2>&1; echo "V=$2 K=${6:-7} P=$3 F=$4 exit $?: $(tail -1 $o | cut -c1-150)"
