#!/usr/bin/env bash
# Recompute both tables with local tools. No downloads or changes to results/.
set -euo pipefail
cd "$(dirname "$0")/.."
GENG=${GENG:-geng}
CXX=${CXX:-c++}
PYTHON=${PYTHON:-python3}
command -v "$GENG" >/dev/null || { echo "Set GENG to the path of nauty's geng." >&2; exit 2; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
"$PYTHON" checks/test_proof.py
"$CXX" -std=c++17 -O3 -Wall -Wextra -pedantic checks/census.cpp -o "$out/census"
for n in {3..10}; do "$GENG" -cq "$n"; done | "$out/census" > "$out/census.csv"
diff -u results/census.csv "$out/census.csv"
for n in {3..8}; do "$GENG" -cq "$n"; done | "$PYTHON" checks/exercise.py > "$out/exercise.json"
diff -u results/exercise.json "$out/exercise.json"
echo "Both files reproduced exactly."
