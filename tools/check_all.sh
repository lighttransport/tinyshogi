#!/usr/bin/env bash
# Local validation bundle for the formalization. CI pauses the expensive
# jobs to save monthly minutes; run this before any push or milestone handoff.
set -euo pipefail
cd "$(dirname "$0")/.."
echo '== c2lean (Gen.lean matches src/shogi.c) =='
python3 formal/tools/c2lean.py --check
echo '== lake build =='
(cd formal && lake build)
echo '== axiom policy =='
formal/tools/axiomcheck.sh
echo '== C vs Lean differential smoke test =='
(cd formal && python3 tools/cdiff.py --n 200 --walks 5 --games 10 --mini 3)
echo '== diff whitespace =='
git diff --check
echo 'all checks passed'
