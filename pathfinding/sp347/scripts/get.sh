#!/bin/bash
# usage: get.sh arxiv ID | eccc YYYY NNN | url NAME URL
P=/home/jussi/sources/pequalnp/side-project347_workdir/papers
UA="Mozilla/5.0 (X11; Linux x86_64) research-client"
case "$1" in
 arxiv) n="arxiv_$2"; curl -sSL -m 90 -A "$UA" -o "$P/$n.abs.html" "https://arxiv.org/abs/$2"; curl -sSL -m 120 -A "$UA" -o "$P/$n.pdf" "https://arxiv.org/pdf/$2";;
 eccc) n="eccc_TR${2:2:2}-$3"; curl -sSL -m 90 -A "$UA" -o "$P/$n.abs.html" "https://eccc.weizmann.ac.il/report/$2/$3/"; curl -sSL -m 120 -A "$UA" -o "$P/$n.pdf" "https://eccc.weizmann.ac.il/report/$2/$3/download/";;
 url) n="$2"; curl -sSL -m 120 -A "$UA" -o "$P/$n.pdf" "$3";;
esac
if head -c 5 "$P/$n.pdf" | grep -q '%PDF'; then pdftotext -layout "$P/$n.pdf" "$P/$n.txt" 2>/dev/null; echo "$n OK $(wc -l < "$P/$n.txt") lines"; else echo "$n NOT-PDF $(head -c 100 "$P/$n.pdf" | tr '\n' ' ')"; fi
