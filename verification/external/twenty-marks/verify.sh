#!/usr/bin/env bash
# Compare each finite check, including all five orientation trees, with the archived counts.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C PYTHONHASHSEED=0 PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE PYTHONPATH

flags=(-std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all)
"${CXX:-c++}" "${flags[@]}" width.cpp -o "$work/width"
"${CXX:-c++}" "${flags[@]}" rotations.cpp -o "$work/rotations"

run() {
  "$@" | tee -a "$work/actual.txt"
}

for script in counts independent axes parallel centers; do
  run python3 "$script.py"
done
run "$work/width"
for mode in 0 1 2 3 4; do
  run "$work/rotations" "$mode" inputs.txt
done
diff -u expected.txt "$work/actual.txt"
