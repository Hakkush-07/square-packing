#!/usr/bin/env bash
set -euo pipefail

# Keep the same entry point inside the environment set by Lake.
exec python3 -IBu "$(dirname "$0")/replay.py" "$@"
