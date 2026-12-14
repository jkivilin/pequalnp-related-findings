#!/bin/bash
# Compile a module of this workdir to an .olean next to its source, or check a file. Usage:
#   ./build.sh mod SP294F/Front      (module, root = this workdir)
#   ./build.sh file lean/Bridge.lean
W=/home/jussi/sources/pequalnp/side-project294_workdir
cd /home/jussi/sources/pequalnp/pequalnp-proofs/lean || exit 1
export PATH="$HOME/.elan/bin:$PATH"
LP=$(lake env printenv LEAN_PATH)
LEANBIN=$(lake env which lean)
if [ "$1" = mod ]; then
  LEAN_PATH="$LP:$W" timeout 3000 fate run --mem 14G --name sp294 -- nice "$LEANBIN" --root="$W" -o "$W/$2.olean" "$W/$2.lean" 2>&1
else
  LEAN_PATH="$LP:$W" timeout 3000 fate run --mem 14G --name sp294 -- nice "$LEANBIN" "$W/$2" 2>&1
fi
echo "exit $?"
