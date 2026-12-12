#!/usr/bin/env bash
# Run a group for review, or all four for the seventeen-cube argument.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )); then
  echo "Usage: bash verify.sh [motion|cross|assignment|propagation]" >&2
  exit 2
fi
groups=(motion cross assignment propagation)
if (( $# == 1 )); then
  case "$1" in
    motion|cross|assignment|propagation) groups=("$1") ;;
    *) echo "Unknown check group: $1" >&2; exit 2 ;;
  esac
fi

work=$(mktemp -d)
trap 'rm -f "$work/test" "$work/actual.txt"; rmdir "$work"' EXIT

check_cpp() {
  echo "  $1.cpp" >&2
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined \
    -fno-sanitize-recover=undefined "$1.cpp" -o "$work/test"
  "$work/test"
}

check_group() {
  case "$1" in
    motion) check_cpp motion/moving ;;
    cross) check_cpp cross/edgefull ;;
    assignment)
      python3 -B -S -m assignment.innerFW
      check_cpp assignment/transverse
      check_cpp assignment/shield
      check_cpp assignment/fork
      check_cpp assignment/junction
      check_cpp assignment/mixed
      ;;
    propagation)
      python3 -B -S -m propagation.shifted
      check_cpp propagation/check
      check_cpp propagation/relay
      check_cpp propagation/propagateW
      check_cpp propagation/eff
      ;;
  esac
}

for group in "${groups[@]}"; do
  echo "Checking $group"
  check_group "$group" > "$work/actual.txt"
  cat "$work/actual.txt"
  diff -u "$group/expected.txt" "$work/actual.txt"
done
