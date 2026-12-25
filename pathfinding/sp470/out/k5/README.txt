The 27 CNFs (58 MB gzipped) are not included; their sha256, variable and clause counts are in results.jsonl.
To regenerate them into a fresh folder: python3 -I tools/k5run.py out/k5/jobs.txt NEWDIR (CNFs land in NEWDIR/cnf; a review regenerated two and matched results.jsonl).
Solving and proof checking need cadical and drat-trim in ../ext/ (not included); without them k5run records ERROR(rc=127) after writing the CNF.
tools/run_slice6.sh needs bin/slice6: cc -O2 -o bin/slice6 tools/slice6.c
The partial proof of the 12-hour tri5_d5 run was deleted on timeout; nothing was checked for it.
