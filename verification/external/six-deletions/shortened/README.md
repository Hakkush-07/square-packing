# Lower bounds for 43 and 58 squares

[Results](../../../../docs/finite-square-packing.md#lower-bounds-for-43-and-58-squares) · [Lean deduction](../../../../SquarePacking/Finite/SixDeletions/Shortened.lean) · [Exact parameters](claims.csv) · [Weight edits](changes.csv) · [Geometric proof](upstream/PROOF.md)

These are the two six-deletion boards immediately below [side nine](../README.md#side-nine). The certificates give $s(43)\ge868/125=6.944$ and $s(58)\ge19951/2500=7.9804$. The exclusions apply to strictly smaller sides, with arbitrary rotations and boundary contact allowed in the original packing.

## Reproduce the proof

Run from the repository root with Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers. For the sanitizer run use GCC or Clang with the undefined-behavior sanitizer available. The driver honors `CXX` and builds in a temporary directory.

```sh
set -o pipefail
dir=verification/external/six-deletions/shortened
python3 -IBu "$dir/verify.py" --jobs 4 --sanitize
lake build SquarePacking.Finite.SixDeletions.Shortened
lake env lean --run "$dir/Export.lean" | python3 -IBu "$dir/verify.py" --check-layout
```

The default [driver](verify.py) runs both checks on both boards. Require exit status zero and `PASS 43 and 58 using both checkers.` The comparison with Lean must print `PASS Lean comparison only.` Use `--quick` for provenance and accounting alone or `--checker cover` and `--checker cross` for the separate CI jobs.

## Why the budgets give lower bounds

Suppose $n$ tiles fit at side $b<B$. [Strict enlargement and a small turn](../../../../SquarePacking/Finite/SevenDeletions/Tilt.lean#L79) give pairwise disjoint **closed** tiles inside the square of side $B$, each with positive reduced tilt. Each tile must collect at least $T$ units of charge.

- A line segment pays its density times the length covered by a tile. Disjoint tiles collect at most its total mass.
- A directional selector prescribes one scalar for each projection direction. It pays a tile when all its projected intervals contain the prescribed scalars. Two disjoint compact convex tiles have disjoint projections in some direction. Thus [a selector pays at most once](../../../../SquarePacking/Finite/StrictCover.lean).

Let $L$ be the line cost rounded up segment by segment, $S$ the exact selector cost, and $C=L+S$. Choose the least integer $T$ above $C/n$. The [one-tile checks](#geometric-checks) establish the threshold for every allowed placement. Summing would force $nT\le C$, which contradicts the last column.

| $n$ | $L$ | $S$ | $T$ | $C$ | $nT-C$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 43 | 37,605,839,768 | 5,324,476,760 | 998,379,455 | 42,930,316,528 | 37 |
| 58 | 51,769,605,796 | 6,241,398,264 | 1,000,189,726 | 58,011,004,060 | 48 |

The margins are exact integer differences in charge units. They give no positive clearance at the endpoint.

## Changes to the weights

The starting data are Joost de Winter's December 19 integer certificates. Write $B=k-d/G$ and $m=kr$. The line arrays are unchanged. The new shortening $d$ changes the physical positions of the line segments and the reflected copies of the selectors.

| $n$ | $k$ | $r$ | Scale $G$ | Old $d$ | New $d$ | Lines | Selectors |
| ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| 43 | 7 | 14 | 997,920,000 | 56,282,680 | 55,883,520 | [99 × 98](data/43/lines.txt) | [3,381 seeds](data/43/selectors.txt) |
| 58 | 8 | 10 | 1,000,000,000 | 19,650,000 | 19,600,000 | [81 × 80](data/58/lines.txt) | [1,417 seeds](data/58/selectors.txt) |

Start with $X_i=iG/r$ for $0\le i\le m$. Subtract $d/2$ at the midpoint and $d$ to its right. The horizontal line at $X_i/G$ has density $r w_{ij}$ on the interval from $X_j/G$ to $X_{j+1}/G$. Include the transpose. The cost is bounded by

```math
L=2\sum_{i,j}\left\lceil\frac{r w_{ij}(X_{j+1}-X_j)}{G}\right\rceil.
```

The search identified boxes with low charge and used a covering linear program to assign extra weights to existing selectors and to new points, mostly on a grid of pitch $1/25$. All original projection values remain unchanged. The [ledger](changes.csv) uses one-based row numbers after the count header. Each weight refers to one copy. All eight symmetries count, including coincidences.

| $n$ | Increases | New points | Sum of increases | Sum of new point weights | Added cost |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 43 | 6 | 16 | 397,335 | 1,673,673 | 16,568,064 |
| 58 | 4 | 31 | 159,270 | 1,196,635 | 10,847,240 |

For a point $(x,y)$ the twelve integers are $G(x+zy)$ followed by $G(y-zx)$ at the six successive values $-1,-7/20,-2/20,0,2/20,7/20$ of $z$. Thus every new point goes through the selector tests. Each `points.txt` contains only zero and the threshold. [charges.py](charges.py) reconstructs the point projections exactly, reverses all 57 edits and checks the two original selector lists, both line arrays, both C++ programs and the proof against the [upstream digests](upstream.sha256).

**The last point at 43.** For any center in $[3.331,3.332]\times[2.218,2.219]$, the squared distance to $(3.472,2.25)$ is at most $0.141^2+0.032^2<0.145^2$. The point lies inside the inscribed disk at every tilt. Reflection about the vertical midline fixes it, so two copies provide $98{,}000$ units there. The eight images cost $392{,}000$ in all. The threshold rises from $998{,}370{,}338$ to $998{,}379{,}455$, an increase of only $9{,}117$. Both geometric checks start over from the full domain with the final weights.

## Geometric checks

Symmetry reduces the tile center to a quarter board and its tilt to a tangent between zero and one. On each box the programs bound the clipped line lengths from below and credit only selectors guaranteed throughout the box. They subdivide whenever the bound falls short. Every initial box must be accounted for and an unresolved leaf fails the run.

| $n$ | [Primary](upstream/src/cover.cpp) roots | Visited boxes | [Second](upstream/src/selector_cross.cpp) roots | Visited boxes |
| ---: | ---: | ---: | ---: | ---: |
| 43 | 17,500 | 3,953,005 | 75,396 | 5,963,590 |
| 58 | 11,767 | 7,911,075 | 62,178 | 9,796,946 |

The two programs implement the same [interpolation argument](upstream/PROOF.md) with different slope cuts, line decompositions and selector expansion. The visited counts include internal nodes and are reference values. The primary implementation allows ties in segment order. The driver checks the full root count independently of that order.

**Lean boundary.** The external input [Board.Checked](../../../../SquarePacking/Finite/SixDeletions/Shortened.lean#L42) requires a lower estimate on clipped intervals and a set of passing selector images for every tilted tile on the board. Lean [integrates the intervals](../../../../SquarePacking/Finite/SevenDeletions/Lines.lean#L166), [extends the finite direction tests](../../../../SquarePacking/Finite/SixDeletions/Directions.lean#L155), and [sums both charges](../../../../SquarePacking/Finite/SixDeletions/Shortened.lean#L54). Each board needs only its own input. The [Lean decoder](Export.lean) separately recomputes the costs and compares all mesh coordinates, line entries and symmetry images with Python. The C++ traversals remain external.

## Sources and licenses

- Joost de Winter supplied the original measures, selectors, interpolation proof and both checkers in the [December 19 archive](https://github.com/JoostdeWinter/square-packing/blob/c2621e8b51b328610b5322ca800105b0b1b5cdc6/lower_bounds_dec19/SquareMath-Integer-Proofs.zip) discussed in [issue 1330](https://github.com/jlevy/squares/issues/1330). The line method builds on [Poojan Vachharajani’s work](https://github.com/jlevy/squares/issues/1261). The second implementation also derives from [Hakan Karakuş’s side-nine checker](../nine/cross.cpp).
- The two C++ sources and geometric proof are unchanged. The Python driver adapts the accounting, symmetry expansion and partition checks to these two certificates. [Upstream credits](upstream/SOURCES.md) · [MIT license](upstream/credits/Joost-de-Winter-MIT.txt) · [Apache 2.0](upstream/credits/LICENSE)
- Hakan Karakuş's contributions here are the new board parameters, changes to the charges and resulting lower bounds. The earlier integer input for 43 differs from de Winter's separate bound of $s(43)>6.94363044577$. See the SquareMath case histories for [43](https://squaremath.org/cases/43.html) and [58](https://squaremath.org/cases/58.html).
