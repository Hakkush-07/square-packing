#!/usr/bin/env bash
# Reproduce the side-three checks for sixteen independently rotating unit cubes.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1 PYTHONHASHSEED=0
unset PYTHONOPTIMIZE PYTHONPATH

compile() {
  local source=$1 output=$2
  shift 2
  "${CXX:-c++}" -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all \
    "$@" "$source" -o "$work/$output"
}

standalone() {
  compile "$1.cpp" test
  "$work/test"
}

midpoints() {
  cd "$root/midpoints"
  for source in *.cpp; do
    echo "$source"
    standalone "${source%.cpp}"
  done
  echo 'All local interval checks passed.'
  python3 enumerate.py > "$work/patterns.txt"
  diff -u patterns.txt "$work/patterns.txt"
  echo 'Assignment counts and patterns reproduced.'
}

forced_points() {
  cd "$root/forced-points"
  for name in mixed large twoarrows cross196 shape shiftedside pairtest d1 reach arc; do
    echo "$name"
    if [[ $name == pairtest ]]; then
      compile pairtest.cpp pairtest
      python3 pairs.py "$work/pairtest"
    else
      standalone "$name"
    fi
  done
  echo 'All ten programs passed.'
}

grouped() {
  cd "$root/grouped"
  for name in side mixedside plain66 mixed66 both facing shapeFar arc16 vertex; do
    echo "$name"
    standalone "$name"
  done
  python3 oblique.py
  compile "$root/forced-points/pairtest.cpp" pairtest
  python3 groups.py "$work/pairtest"
}

patches() {
  cd "$root/grouped"
  for name in hpatch asym pairgroup pairordinary; do
    echo "$name"
    standalone "$name"
  done
}

local_geometry() {
  cd "$root/local"
  echo width
  compile width.cpp width
  for script in off common0 common8; do python3 "$script.py" "$work/width"; done
  echo 'PASS local'
}

two() {
  cd "$root/two"
  compile "$root/forced-points/pairtest.cpp" pairtest
  compile wall1.cpp wall
  compile cw.cpp cw
  PYTHONPATH="$root/local" python3 twocentres.py "$work/pairtest" "$work/wall" "$work/cw"
  compile wall1.cpp mixed -DFULLCORNER
  python3 lasttwo.py "$work/wall" "$work/mixed"
  echo check1
  compile check1.cpp check1
  python3 reach.py "$work/check1"
  python3 fourshort.py "$work/check1"
  echo 'PASS two'
}

standard() {
  cd "$root/standard"
  standalone standard_pair
  standalone standard_side
  echo 'PASS standard'
}

side() {
  cd "$root/side"
  for name in finish negative central19 upper19; do
    echo "$name"
    standalone "$name"
  done
  echo mix
  compile mix.cpp mix
  python3 outgoing.py "$work/mix"
  python3 push.py "$work/mix"
  echo 'PASS side'
}

run_group() {
  local group=$1 expected="$root/$1/expected.txt"
  echo "Checking $group" >&2
  case "$group" in
    tables)
      python3 "$root/local/independent.py"
      python3 "$root/local/certificate.py"
      return ;;
    midpoints) midpoints > "$work/actual.txt" ;;
    forced-points) forced_points > "$work/actual.txt" ;;
    grouped) grouped > "$work/actual.txt" ;;
    patches) expected="$root/grouped/patches.txt"; patches > "$work/actual.txt" ;;
    local) local_geometry > "$work/actual.txt" ;;
    two) two > "$work/actual.txt" ;;
    standard) standard > "$work/actual.txt" ;;
    side) side > "$work/actual.txt" ;;
    *) echo "Unknown group: $group" >&2; return 2 ;;
  esac
  diff -u "$expected" "$work/actual.txt"
  echo "Matched $group"
}

if (( $# > 1 )); then
  echo 'Usage: bash verify.sh [all|new|tables|midpoints|forced-points|grouped|patches|local|two|standard|side]' >&2
  exit 2
fi
case ${1:-all} in
  all)
    for prior in side-three-covers oblique side-three; do bash "$root/../$prior/verify.sh"; done
    for group in midpoints forced-points grouped patches tables local two standard side; do
      (run_group "$group")
    done ;;
  new) for group in tables local two standard side; do (run_group "$group"); done ;;
  *) run_group "$1" ;;
esac
