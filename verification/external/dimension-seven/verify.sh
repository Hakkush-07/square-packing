#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

work=$(mktemp -d)
trap 'rm -f "$work/allocation" "$work/seven" "$work/inputs.txt" "$work/actual.txt"; rmdir "$work"' EXIT
for program in allocation seven; do
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined \
    -fno-sanitize-recover=undefined "$program.cpp" -o "$work/$program"
  "$work/$program" --inputs
done > "$work/inputs.txt"
diff -u inputs.txt "$work/inputs.txt"

for program in allocation seven; do
  "$work/$program"
done > "$work/actual.txt"
cat "$work/actual.txt"
diff -u expected.txt "$work/actual.txt"
