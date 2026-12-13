#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -I verify.py > "$work/python.txt"
diff -u expected.txt "$work/python.txt"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all verify.cpp -o "$work/verify"
"$work/verify" < weights.txt > "$work/cpp.txt"
diff -u expected.txt "$work/cpp.txt"
cat "$work/python.txt"
