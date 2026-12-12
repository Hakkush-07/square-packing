#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work/slabs" "$work/actual.txt"; rmdir "$work"' EXIT
"${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -fsanitize=undefined \
  -fno-sanitize-recover=undefined slabs.cpp -o "$work/slabs"
"$work/slabs" < inputs.txt | tee "$work/actual.txt"
diff -u expected.txt "$work/actual.txt"
