# Stops the twin of a case once the other variant has completed it (a finished search or a found solution). Reads out/cases2.log; never edits any script. Ends when the job ends.
cd "$(dirname "$0")/.."
while pgrep -f "tools/run_all2.sh" > /dev/null; do
  grep " exit 0 " out/cases2.log | while read b v k p f rest; do
    P=${p#P=}; F=${f#F=}; V=${v#V=}
    [ "$V" = 47 ] || continue
    if [ "$b" = quot ]; then twin=quot2; else twin=quot; fi
    for pid in $(pgrep -f "^\./bin/$twin 47 $P $F 1 7$"); do kill $pid && echo "$(date -u +%H:%M) stopped $twin 47 $P $F (settled by $b)" >> out/twin_watch.log; done
  done
  sleep 30
done
