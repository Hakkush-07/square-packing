#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Pin the proposed rectangles. The verifiers reconstruct the entire subdivision.
echo "8919aa8f6b53e6df03c2495e4717605cf3eadceb4bdd44de63a6940bb0a5a88a  background.txt" |
    shasum -a 256 -c -
# Quarter leaves, paid, supplementary, six witness counts, base and added areas.
echo 'counts 71112583 4213871 41285087 3131018 3423338 7078180 6730663 1445572 3804854 301417204603045 1351998540' > "$tmp/expected"
for method in check replay; do
    "${CXX:-g++}" -std=c++17 -O3 "$method.cpp" -o "$tmp/$method"
    "$tmp/$method" background.txt | tee "$tmp/$method.log"
    grep -E '^(period|atom|threshold|cost) ' "$tmp/$method.log" | diff -u inputs.txt -
    grep '^counts ' "$tmp/$method.log" | diff -u "$tmp/expected" -
done

# Also check the finite, fifteen-step decimal estimate in Section 4.
python3 -IB - <<'PY'
from fractions import Fraction as F
from pathlib import Path

rows = [list(map(int, line.split()[1:])) for line in Path("inputs.txt").read_text().splitlines()]
(w, h), (_, _, heavy), (_, _, light), (k, d), (price,) = rows
area = w * h
ratio = F(k * area, d * price)
if ratio != F(227122773650525, 127238609992919):
    raise SystemExit("incorrect normalized bound")
q = 1 + 2 * price
sigma = F(price - heavy - light, area) + F(2, area * q**2)
if sigma >= F(16, 100):
    raise SystemExit("paid fraction too large")
t = ratio * F(q - 2, q + 1)
b = 1 - F(16, 100)**15 - F(1, 10**10) / (1 - F(16, 100))
if t * b <= F(178501457, 100000000):
    raise SystemExit("finite estimate too small")
print(f"PASS  exact ratio {ratio} and finite strict decimal")
PY
