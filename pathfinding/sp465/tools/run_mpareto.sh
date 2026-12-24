cd "$(dirname "$0")/.."
./bin/mpareto${1:-5} ${2:-1e11} > out/mpareto${1:-5}.out 2>&1; tail -22 out/mpareto${1:-5}.out
