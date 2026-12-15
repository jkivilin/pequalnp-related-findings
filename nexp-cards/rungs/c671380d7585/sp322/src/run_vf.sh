#!/bin/sh
# Vanishing-flat codimension of sampled primitive words (2 < ratio <= 4): walk -> s4_vc.
# Output data/vf_m<m>_r<r>.txt: m r ratio delta deg vc
cd "$(dirname "$0")/.." || exit 1
for mr in "8 4 4" "8 5 4" "9 4 3" "9 5 3" "9 6 3" "10 5 3" "10 6 3" "10 7 3"; do
	set -- $mr
	out=data/vf_m$1_r$2.txt
	python3 -I src/s4_vf_walk.py "$1" "$2" 20000 7 20 > data/vf_words_m$1_r$2.txt
	awk '{print $1, $6}' data/vf_words_m$1_r$2.txt | src/s4_vc "$3" > data/vf_vc_m$1_r$2.txt
	paste -d' ' data/vf_words_m$1_r$2.txt data/vf_vc_m$1_r$2.txt | awk '{print $1, $2, $3, $4, $5, $7}' > "$out"
	echo "m=$1 r=$2 words=$(wc -l < "$out") vc-histogram: $(awk '{print $6}' "$out" | sort | uniq -c | tr '\n' ' ')"
done
