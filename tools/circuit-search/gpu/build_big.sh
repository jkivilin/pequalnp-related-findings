#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Build bighost and big.comp for NI inputs, K gates and RW words of 32 rows; prints the directory.
# PATIENCE overrides the restart limit. OUT: output directory (default out/ above gpu/).
set -eu
[ $# -eq 3 ] || { echo 'usage: build_big.sh NI K RW' >&2; exit 2; }
here=$(dirname "$(readlink -f "$0")"); ni=$1 k=$2 rw=$3
out=${OUT:-$here/../out}/gpubig/n$ni-k$k-w$rw${PATIENCE:+-p$PATIENCE}
mkdir -p "$out"
nice gcc -O2 -Wall -Wextra -DNI="$ni" -DK="$k" -DRW="$rw" -o "$out/bighost" "$here/bighost.c" -lvulkan
nice glslangValidator --quiet -V --target-env vulkan1.3 -DNI="$ni" -DK="$k" -DRW="$rw" \
  ${PATIENCE:+-DPATIENCE=${PATIENCE}u} -o "$out/big.spv" "$here/big.comp"
echo "$out"
