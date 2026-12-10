#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Build the GPU searcher: one host binary and one SPIR-V file per memory layout.
# Usage: build.sh [NV K]   (default 7 19); the target is a run-time option of the host
# NOTS=not: allow NOT gates. NOTS=notgate: also demand a NOT that reads a gate.
#   Both build layouts 1 and 2 only. NOT_PENALTY: score while the demand is unmet.
# OUT: output directory (default ../out). PATIENCE: override the restart limit compiled into the kernels.
# ROWS=32 or 64: score fewer rows, for targets with that few; narrower and faster.
# DISTINCT=1: mutations never wire both operands of a gate to the same wire.
# UPHILL=1: most walkers sometimes accept one more wrong row.
# MAX_NOT=N (with NOTS=not): each used NOT beyond N costs EXCESS_PENALTY (default 2) rows.
# SIZE_TARGET=T: K is the genome length; a hit is correct with at most T gates in use, and the score
#   prefers fewer active gates among equally correct circuits (K <= 32).
set -eu
[ $# -eq 0 ] || [ $# -eq 2 ] || { echo 'usage: build.sh [NV K]' >&2; exit 2; }
here=$(dirname "$(readlink -f "$0")"); nv=${1:-7} k=${2:-19}
case ${NOTS:-} in
  '') flags=(); layouts='0 1 2 3' ;;
  not) flags=(-DALLOW_NOT=1); layouts='1 2' ;;
  notgate) flags=(-DNEED_NOT=1); layouts='1 2' ;;
  *) echo "build.sh: NOTS must be not or notgate" >&2; exit 2 ;;
esac
out=${OUT:-$here/../out}/gpu/n$nv-k$k${NOTS:+-$NOTS}${NOT_PENALTY:+-pen$NOT_PENALTY}${PATIENCE:+-p$PATIENCE}
out=$out${ROWS:+-r$ROWS}${DISTINCT:+-distinct$DISTINCT}${UPHILL:+-uphill$UPHILL}
out=$out${MAX_NOT:+-maxnot$MAX_NOT}${EXCESS_PENALTY:+-xp$EXCESS_PENALTY}${SIZE_TARGET:+-size$SIZE_TARGET}
mkdir -p "$out"
nice gcc -O2 -Wall -Wextra -DNV="$nv" -DK="$k" "${flags[@]}" \
  ${NOT_PENALTY:+-DNOT_PENALTY=$NOT_PENALTY} ${ROWS:+-DROWBITS=$ROWS} \
  ${MAX_NOT:+-DMAX_NOT=$MAX_NOT} ${EXCESS_PENALTY:+-DEXCESS_PENALTY=$EXCESS_PENALTY} \
  ${SIZE_TARGET:+-DSIZE_TARGET=$SIZE_TARGET} -o "$out/host" "$here/host.c" -lvulkan
for l in $layouts; do
  nice glslangValidator --quiet -V --target-env vulkan1.3 -DNV="$nv" -DK="$k" -DLAYOUT=$l "${flags[@]}" \
    ${NOT_PENALTY:+-DNOT_PENALTY=${NOT_PENALTY}u} ${PATIENCE:+-DPATIENCE=${PATIENCE}u} \
    ${ROWS:+-DROWBITS=$ROWS} ${DISTINCT:+-DDISTINCT=$DISTINCT} ${UPHILL:+-DUPHILL=$UPHILL} \
    ${MAX_NOT:+-DMAX_NOT=$MAX_NOT} ${EXCESS_PENALTY:+-DEXCESS_PENALTY=${EXCESS_PENALTY}u} \
    ${SIZE_TARGET:+-DSIZE_TARGET=$SIZE_TARGET} \
    -o "$out/layout$l.spv" "$here/cgp.comp"
done
echo "$out"
