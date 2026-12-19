#!/usr/bin/env bash
# Use a fresh geometric run for every budget, including the neighbor tests at 114.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
mode=${1:-all}
case "$mode" in
    all) counts=(42 57 74 93 114 137 162 189) ;;
    small) counts=(42 57 74 93) ;;
    42|57|74|93|114|137|162|189) counts=("$mode") ;;
    *) echo "Usage: bash verify.sh [all|small|42|57|74|93|114|137|162|189]" >&2; exit 2 ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
opts=(-std=c++17 -O3 -fopenmp -fsanitize=signed-integer-overflow -fno-sanitize-recover=all)
if [[ $(uname -s) == Darwin ]]; then
    # Homebrew GCC on macOS supports overflow traps without libubsan.
    opts+=(-fsanitize-undefined-trap-on-error)
fi
build() {
    "${CXX:-g++}" "${opts[@]}" "$1.cpp" -o "$tmp/$2"
}

# The order of PAY lines depends on OpenMP scheduling. Keep duplicates.
compare() {
    sort "reference/$1.txt" > "$tmp/expected"
    sort "$tmp/$1.txt" > "$tmp/actual"
    diff -u "$tmp/expected" "$tmp/actual"
}

for n in "${counts[@]}"; do
    echo "Checking $n unit squares with $OMP_NUM_THREADS threads"
    case "$n" in
        42|57|74|93) code=lines ;;
        162) code=selectors ;;
        *) code="$n/verify" ;;
    esac
    exe=${code##*/}
    if [[ "$code" != lines || ! -x "$tmp/lines" ]]; then build "$code" "$exe"; fi
    "$tmp/$exe" "data/$n.txt" | tee "$tmp/$n.txt"
    compare "$n"
    case "$n" in
        114)
            build 114/local local
            "$tmp/local" data/114.txt | tee "$tmp/114-local.txt"
            compare 114-local ;;
        137)
            build 137/direct direct
            "$tmp/direct" data/137.txt "$tmp/137.txt" ;;
        189)
            build 189/cross cross
            "$tmp/cross" data/189.txt | tee "$tmp/189-cross.txt"
            compare 189-cross ;;
    esac
    python3 -IBu check.py "$n" "$tmp"
done
echo "PASS seven deletions ($mode)"
