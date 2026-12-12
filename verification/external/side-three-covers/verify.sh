#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../../.."
dir=verification/external/side-three-covers
targets=(SquarePacking.CubePacking.SideThree.Orientation.Certificate)
if [[ $# == 0 ]]; then
  targets+=(SquarePacking.CubePacking.SideThree.{Patch.Triangle,Transverse}.Certificate)
  targets+=(SquarePacking.CubePacking.Seventeen.{FaceTest,EdgeSegments}.Certificate)
elif [[ $# != 1 || $1 != orientation ]]; then
  echo "usage: $0 [orientation]" >&2
  exit 2
fi

if [[ ${SQPACK_SKIP_BUILD:-0} != 1 ]]; then
  lake build "${targets[@]}"
fi
lake env lean --run "$dir/VerifyOrientation.lean" "$dir/orientation.txt"
if [[ $# == 0 ]]; then
  lake env lean --run "$dir/Verify.lean" "$dir"
fi
