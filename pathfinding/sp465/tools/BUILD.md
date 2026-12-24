# Building the C programs of this folder

All binaries go to bin/ (not kept in published copies). Compiler: gcc; run every program through its run_*.sh script under a memory cap.

    mkdir -p bin
    gcc -O2 -fopenmp -Wall -o bin/dmsize5 tools/dmsize5.c            # T07s, 5 inputs; needs about 5 GB at size 13
    gcc -O2 -fopenmp -Wall -o bin/msize6  tools/msize6.c             # monotone sizes, 6 inputs
    gcc -O2 -fopenmp -Wall -o bin/dmsize6 tools/dmsize6.c            # T07s, 6 inputs, partial; about 3 GB with hash bits 28
    gcc -O2 -Wall -DN=3 -o bin/mpareto3 tools/mpareto.c              # T14
    gcc -O2 -Wall -DN=4 -o bin/mpareto4 tools/mpareto.c
    gcc -O2 -Wall -DN=5 -DSHOW=100000 -o bin/mpareto5 tools/mpareto.c   # SHOW must be at least 1200 for out/mpareto5.out to list every function
    gcc -O2 -fopenmp -Wall -DN=3 -o bin/dpareto3 tools/dpareto.c     # T14b
    gcc -O2 -fopenmp -Wall -DN=4 -o bin/dpareto4 tools/dpareto.c
    for n in 2 3 4 5 6 7 8; do gcc -O2 -Wall -DN=$n -o bin/pdt$n tools/pdt.c; done   # parity decision trees

Order for T07s at 6 inputs: tools/run_dmsize6.sh 8 28 first writes out/msize6_all.txt (156 MB, the monotone size of every monotone 6-input function) with bin/msize6 and then runs bin/dmsize6.
tools/run_msize6.sh needs out/T07_6_counterexamples.txt (the 26 classes of T07), which is in out/.
