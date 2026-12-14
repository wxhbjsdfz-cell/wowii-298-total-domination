#!/usr/bin/env bash
# Run from a clean checkout with nauty, Clang or GCC, and Python 3.10+.
set -euo pipefail
cd "$(dirname "$0")/.."
GENG=${GENG:-geng}
CXX=${CXX:-c++}
PYTHON=${PYTHON:-python3}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
"$PYTHON" checks/test_classification.py
"$CXX" -std=c++17 -O3 -Wall -Wextra -pedantic checks/classification.cpp -o "$out/classify"
{
  for n in {3..10}; do "$GENG" -cq "$n"; done
  for n in {11..15}; do "$GENG" -cq "$n" "$((n-1)):$((n+1))"; done
} | "$out/classify" > "$out/classification.csv"
diff -u results/classification.csv "$out/classification.csv"
for n in {3..9}; do "$GENG" -cq "$n"; done | "$PYTHON" checks/hosts.py > "$out/hosts.json"
diff -u results/hosts.json "$out/hosts.json"
echo "Both classification files reproduced exactly."
