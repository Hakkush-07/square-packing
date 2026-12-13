# Checking the 16-cube argument

The proposed computer-assisted proof rules out a packing of 16 independently oriented unit cubes in a cube of side less than three. The reduction from a real packing to finite incidence data and the construction of the point lists for the local tests are open to independent mathematical review. [Result and diagram](../../../results/finite-cube-packing.md#sixteen-cubes-and-the-common-face) · [Ownership of the eighteen marks](ownership.md) · [Common face and case index](common-face.md)

## Reproducing the checks

Run these commands from the repository root. The full replay starts with the existing side-three verifiers. It requires the project's Lean toolchain and mathlib dependencies, Bash, Python 3.10+ with its standard library, and a C++17 compiler supporting signed 128-bit integers and the undefined-behavior sanitizer. The shorter replay requires only Bash, C++ and Python. Set `CXX` to select the compiler. The scripts build in a temporary directory and check the complete outputs.

```sh
lake build SquarePacking.CubePacking.Sixteen
bash verification/external/sixteen/verify.sh all

# The common-face enumeration and the four new groups of geometric checks
bash verification/external/sixteen/verify.sh new

# A single group, for example the two enumerations and the Lean table comparison
bash verification/external/sixteen/verify.sh tables
```

| Group | What to inspect | Recorded data |
| --- | --- | --- |
| Earlier side-three work, included by `all` | The 42-mark cover, corner patch, transverse estimate, edge motion, assignment and propagation rules | [Five subdivisions](../side-three-covers/README.md) · [Oblique coefficients](../oblique/README.md) · [Four geometric searches](../side-three/README.md) |
| `midpoints` | The number of tiles missing all midpoints, the possible six-miss arrangements, the fixed-point and half-wing tests | [Search output](midpoints/expected.txt) · [Edge assignments](midpoints/patterns.txt) |
| `forced-points` | Exclusion of six misses, all eighteen marks occupied, at least one grouped tile if all twelve midpoint owners differ | [Search output](forced-points/expected.txt) · [Assignments and disjoint edge pairs](forced-points/pairs.py) |
| `grouped`, `patches` | Grouped tile reach, cycles of face assignments, exclusion of all twelve-owner arrangements | [Group census](grouped/expected.txt) · [Four patch searches](grouped/patches.txt) |
| `tables` | Two independent enumerations agree on 194 lists. Compare both views and every obstruction label with the table used by Lean | [First enumeration](local/enum3.py) · [Second enumeration](local/independent.py) · [Table comparison](local/certificate.py) |
| `local` | Five tests for an off-face centre and two contradictions involving owners of edges 0 and 8 | [Point lists](local/) · [Search output](local/expected.txt) |
| `two` | Other owners with two face centres. Reproduce the 95 basic and 45 extended exclusions, then test the surviving rows | [32 rows](two/rows.txt) · [Search output](two/expected.txt) |
| `standard` | Points forced into the two neighboring single-face tiles for the first family without a paired owner | [Tests](standard/) · [Search output](standard/expected.txt) |
| `side` | One-neighbor contradictions, grouped edges, fixed-point propagation and the central tile in case 19 | [Tests](side/) · [Search output](side/expected.txt) |

Each named group also works as a single argument to `verify.sh`. The case index gives the mathematical steps for rows excluded by face counting, convexity or a cycle. In the paired-owner searches a first return field of zero denotes an inconclusive attempt. Those assignments pass to another test or to the list of 32 survivors. The per-group output comparisons include the successful later exclusions. [Paired-owner driver](two/twocentres.py) · [Index of both branches](common-face.md#the-two-branches)

## What Lean proves

The public theorem takes four geometric inputs. Given them, Lean proves that a side below three is impossible for 16, extends the equality through 27 using monotonicity and the cubic grid, and derives the eleven-deletion bound. [The three theorems](../../../SquarePacking/CubePacking/Sixteen.lean) · [Shared interval argument](../../../SquarePacking/CubePacking/SideThree/Bounds.lean)

| Input | Statement used by Lean | Where the mathematics enters |
| --- | --- | --- |
| `OwnerReduction` | A separated strict packing admits a translation and signed view in which all twelve midpoints and six face centres have owners. Only edges 7 and 10 share a tile, which owns at most one face centre. | [Separation and midpoint count](ownership.md) · [Actual tile and mark definitions](../../../SquarePacking/CubePacking/Sixteen/Face.lean) |
| `FaceTests` | The repeated owner has a face centre. Single-tile width tests and the forbidden points supplied by neighboring tiles exclude off-face centres. | [Zero-centre and off-face arguments](common-face.md#which-face-centre-belongs-to-the-repeated-owner) |
| `AssignmentRules` | Actual owners, ordinary corner patches, directed rectangles, grouped triples and face assignments realize choices obeying the incidence and charge conditions. | [Local rules and labels](common-face.md#from-the-face-count-to-194-patterns) · [Definition of a realization](../../../SquarePacking/CubePacking/Sixteen/Assignments.lean) |
| `LocalTests` | The recorded geometric obstructions apply to the corresponding families in both signed views. Two families supply explicit point-membership implications for different tiles. | [All row numbers and their tests](common-face.md#the-two-branches) · [Geometric hypotheses](../../../SquarePacking/CubePacking/Sixteen/Geometry.lean) |

Lean uses disjointness to identify the other marks missed by the repeated tile. It eliminates the five wrong faces and proves that the convex hull of the two midpoints and the remaining centre lies in the tile. Independently of all four inputs, the kernel checks the incidence arithmetic, coverage of the case table, the 194 distinct representatives, their reflected entries, and the sizes of the two branches. For the four short-reach rows Lean identifies the three ordinary corner patches, the relevant rectangles, and every midpoint and face centre belonging to the edge-0 tile. It then applies the two local reach tests to those actual tiles and uses their disjointness. The other five-point collision also uses disjointness in Lean. [Face and triangle](../../../SquarePacking/CubePacking/Sixteen/Face.lean) · [Geometric assignments](../../../SquarePacking/CubePacking/Sixteen/Assignments.lean) · [Incidence rules](../../../SquarePacking/CubePacking/Sixteen/Incidence.lean) · [Kernel census](../../../SquarePacking/CubePacking/Sixteen/Cases.lean) · [Case table](../../../SquarePacking/CubePacking/Sixteen/Table.lean)

The C++ interval arithmetic and the derivation of each call's prescribed and forbidden points are external to the Lean kernel. The [earlier 17-cube theorem](../side-three/proof.md#scope-of-verification) has its own inputs and replay commands.
