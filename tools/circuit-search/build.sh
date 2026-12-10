#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Build cgp specialised for one task shape and print the path of the binary.
# Usage: build.sh TARGET K MODE
# OUT: output directory (default out/ next to this script). CFLAGS_EXTRA: extra compiler flags.
# RNG=aes: random numbers from libgcrypt AES-CTR instead of xorshift.
set -eu
[ $# -eq 3 ] || { sed -n '3,5s/^# //p' "$0" >&2; exit 2; }
here=$(dirname "$(readlink -f "$0")"); out=${OUT:-$here/out}; mkdir -p "$out"
cc=(nice gcc -O3 -march=native -fopenmp -Wall -Wextra ${CFLAGS_EXTRA:-})
libs=(); suffix=
if [ "${RNG:-}" = aes ]; then cc+=(-DCGP_RNG_AES); libs=(-lgcrypt); suffix=-aes; fi
generic=$out/cgp$suffix
[ "$generic" -nt "$here/cgp.c" ] || { "${cc[@]}" -o "$generic.$$" "$here/cgp.c" "${libs[@]}"; mv "$generic.$$" "$generic"; }
flags=$("$generic" --flags "$1" "$2" "$3")
bin=$out/cgp$(sed -E 's/-DCGP_([A-Z]+)=([0-9]+)/-\L\1\E\2/g; s/ //g' <<<"$flags")$suffix
if ! [ "$bin" -nt "$here/cgp.c" ]; then
  "${cc[@]}" $flags -o "$bin.$$" "$here/cgp.c" "${libs[@]}"; mv "$bin.$$" "$bin"
fi
echo "$bin"
