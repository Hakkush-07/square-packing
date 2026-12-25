#!/usr/bin/env bash
# Replay the two selector fields independently. Use --diagnostics for a short check.
set -euo pipefail
cd -- "$(dirname -- "$0")"

full=yes
if [[ ${1:-} == --diagnostics ]]; then full=no; shift; fi
if [[ $# -eq 0 ]]; then set -- 17 18; fi
for k in "$@"; do
    case "$k" in
        17|18) ;;
        *) echo "Usage: bash verify.sh [--diagnostics] [17|18 ...]" >&2; exit 2 ;;
    esac
done

tmp=$(mktemp -d)
trap 'rm -f -- "$tmp/recheck" "$tmp/verify"; rmdir "$tmp"' EXIT
flags=(-std=c++17 -O3 -pthread -fsanitize=signed-integer-overflow -fno-sanitize-recover=all)
# Homebrew GCC can trap directly when the UBSan runtime is unavailable.
if [[ $(uname -s) == Darwin ]] && ! "${CXX:-c++}" --version | grep -qi clang; then
    flags+=(-fsanitize-undefined-trap-on-error)
fi
"${CXX:-c++}" "${flags[@]}" recheck.cpp -o "$tmp/recheck"
if [[ $full == yes ]]; then
    "${CXX:-c++}" "${flags[@]}" verify.cpp -o "$tmp/verify"
fi

for k in "$@"; do
    echo "Checking side $k"
    python3 -IBu budget.py "$k"
    "$tmp/recheck" "$k"
    python3 -IBu crosscheck.py "$k"
    if [[ $full == yes ]]; then
        "$tmp/verify" "$k" "$k/cover.txt" "$k/credits.txt"
    fi
done
if [[ $full == no ]]; then echo "Diagnostics only. Omit --diagnostics for continuous coverage."; fi
