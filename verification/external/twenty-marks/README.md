# Twenty marks at side three

The proposed computer-assisted proof gives $\tau_3(3)=20$ for closed unit cubes. The same minimum holds for cubes with at least one edge parallel to a coordinate axis. A boundary contact counts in both statements, and the parallel axis may vary between cubes. The two upper-bound checks use the same twenty points. [Result and coordinates](../../../results/unavoidable-sets.md#twenty-marks-at-side-three) · [Geometric deductions](proof.md)

## Replay

From the repository root run

```sh
bash verification/external/twenty-marks/verify.sh
```

The runner uses Bash, Python 3.9 or newer with its standard library, and a C++17 compiler supporting signed 128-bit integers and the undefined-behaviour sanitizer. It enables Python assertions, builds in a temporary directory and compares the entire output against the recorded counts. No sampling or numerical optimization enters the replay. [Runner](verify.sh) · [Expected output](expected.txt)

| Check | What it establishes | Expected output |
| --- | --- | --- |
| [First enumeration](counts.py) | Necessary labels for an unrestricted 19-point cover, reducing the placements of one or two face points by symmetry | 4,747 layouts after the slab tests, three surviving layouts |
| [Independent enumeration](independent.py) | The same obstruction, using signed faces, individual corner labels and every symmetric placement | 8,620 layouts after the slab tests, 36 surviving layouts, 252 compatible labellings |
| [Enumeration with an axial edge](axes.py) | Necessary labels using only cubes with a coordinate-parallel edge | 81,144 layouts after the slab tests. With two face points, 36 layouts and 252 labellings. With one, 36 layouts and 744 labellings, of which 12 reach the final diamond test. |
| [Axial upper bound](parallel.py) | Every rotation of a planar square in each relevant axial slab meets a projected mark | 12 planar tests, 30 terminal angular intervals, maximum depth 9 |
| [Centre reduction](centers.py) | Polynomial inequalities for the box and disk tests, followed by the subdivision of possible centres | 240 univariate and 720 bivariate Bernstein coefficients, 1,364 terminal centre boxes |
| [Width of the chord interval](width.cpp) | Two inequalities used to cover a strip of centres | 2,281,173 orientation nodes, maximum depth 33 |
| [Arbitrary orientations](rotations.cpp) | Excludes a missed cube in each of the five remaining centre regions | All five runs close, with the counts below |

The three layouts in the first enumeration use its chosen representatives. The second counts every symmetric placement. Both inspect all compatible edge labellings and check which edges could support a mark in the central cube. The small rotation in the geometric proof eliminates the survivors. The axial enumeration uses fewer geometric restrictions and therefore has additional survivors. [Lower-bound argument](proof.md#why-nineteen-marks-fail)

| Mode | Region | Orientation nodes | Assignment nodes | Maximum depth |
| ---: | --- | ---: | ---: | ---: |
| 0 | $C_1$ | 148,858 | 1,333,694 | 26 |
| 1 | $D$ | 3,833,016 | 35,633,173 | 37 |
| 2 | $A$ | 5,323,006 | 45,492,606 | 40 |
| 3 | $B$ | 241,166 | 1,360,394 | 34 |
| 4 | $C_2$ | 110,262 | 561,467 | 23 |

The first 20 rows of the input are the marks in thousandths about the centre of the container. Each remaining row names a region and gives the lower and upper endpoints for $x,|y|,|z|$ in that order, in the same units. The centre checker verifies the two reflection symmetries and the partners of the marked chords it uses. The orientation checker reads the same rows, changes the distinguished wall and subtracts $1/2$ along its normal. The following commands compare both tables with Lean. [Input table](inputs.txt) · [Lean coordinates and regions](../../../SquarePacking/Piercing/SideThree/Twenty/Data.lean)

```sh
lake build SquarePacking.Piercing.SideThree.Twenty
dir=verification/external/twenty-marks
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

## What Lean proves

Lean constructs a contained unit cube missing every mark in a normalized two-face layout. It also proves that signed coordinate permutations preserve unavoidability, pads a smaller cover to exactly 19 marks inside the box, and derives the lower bound from the layout reduction. For the upper bound it checks that the twenty listed points are distinct and in the container, and deduces coverage from the centre reduction and the five regional bounds. [Escaping rotation](../../../SquarePacking/Piercing/SideThree/Twenty/Escape.lean) · [Piercing theorem](../../../SquarePacking/Piercing/SideThree/Twenty.lean)

The equality takes three explicit inputs. The lower input says that an unavoidable 19-point set would have one of the two-face layouts up to symmetry. The others say that a missed tile would have its centre in one of the five regions and that the marks cover tiles in each such region. The geometric derivations connecting actual tiles to the labels, chord estimates and interval tests remain open to independent review. The stronger lower bound using only axial edges, including its one-face case, is given by the geometric argument and its separate enumeration. [Proof guide](proof.md) · [Public signatures](../../Signatures.lean)

The two unrestricted enumerations and the 30-leaf check come from the working note *How many points hit every unit cube?*. The axial lower bound and the general upper bound come from *Twenty points suffice* and its verification bundle of 12 December 2026. The inner-box estimate uses Hosono’s cube-centre inequality and the zero-entry argument in Karakuş’s 22-cube manuscript. [Earlier 21-mark argument](../../../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.pdf)
