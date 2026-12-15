#!/bin/sh
# Longer walks where run_vf.sh sampled few words (degree 5 and 6 at m = 10, 11).
cd "$(dirname "$0")/.." || exit 1
for mr in "10 5 200000 5" "11 6 200000 5"; do
	set -- $mr
	out=data/vf_m$1_r$2_long.txt
	python3 -I src/s4_vf_walk.py "$1" "$2" "$3" 11 "$4" > data/vf_words_m$1_r$2_long.txt
	awk '{print $1, $6}' data/vf_words_m$1_r$2_long.txt | src/s4_vc 3 > data/vf_vc_m$1_r$2_long.txt
	paste -d' ' data/vf_words_m$1_r$2_long.txt data/vf_vc_m$1_r$2_long.txt | awk '{print $1, $2, $3, $4, $5, $7}' > "$out"
	echo "m=$1 r=$2 words=$(wc -l < "$out") vc-histogram: $(awk '{print $6}' "$out" | sort | uniq -c | tr '\n' ' ') min-delta: $(awk 'NR==1||$4<d{d=$4} END{print d}' "$out")"
done
