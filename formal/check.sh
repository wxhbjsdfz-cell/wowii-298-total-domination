#!/usr/bin/env bash
# Run from any directory. Use --no-cache if dependencies are already built.
set -euo pipefail
cd "$(dirname "$0")"
get_cache=1
online=0
for arg in "$@"; do
  case "$arg" in
    --no-cache) get_cache=0 ;;
    --online) online=1 ;;
    *) echo "usage: bash check.sh [--no-cache] [--online]" >&2; exit 2 ;;
  esac
done
if [ "$online" -gt 0 ]; then
  python3 audit_sources.py --online
else
  python3 audit_sources.py
fi
if [ "$get_cache" -eq 1 ]; then
  # Only download the transitive closure of the imports in this project.
  modules=()
  while IFS= read -r name; do
    modules+=("$name")
  done < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}
                $1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' \
                 Wow298/*.lean official/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/*.lean \
             | LC_ALL=C sort -u)
  test "${#modules[@]}" -gt 0
  lake exe cache get "${modules[@]}"
fi
lake --wfail build
lake env leanchecker -v Wow298
lake env leanchecker --fresh -v Wow298
echo "Build, axiom checks and fresh replay passed."
