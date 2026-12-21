# Checking the 16-cube argument

The argument combines Lean with exhaustive geometric checks. Lean derives the side-three interval through 27 and the eleven-deletion bound from explicit hypotheses on actual tiles. The external programs check real inequalities, enumerate signed configurations and search for admissible rotations and translations. [Result and diagram](../../../results/finite-cube-packing.md#sixteen-cubes-and-the-common-face) · [Ownership of the eighteen marks](ownership.md) · [Common face and case index](common-face.md)

## Reproducing the checks

Run these commands from the repository root. Use the project's Lean toolchain and mathlib dependencies, Bash, Python 3.10+, `z3-solver==4.15.4.0` and a C++17 compiler with signed 128-bit integers and the undefined-behavior sanitizer. Set `CXX` to select the compiler. The full replay includes the earlier interval searches. Run the continuous reductions separately, as in [CI](../../../.github/workflows/verify.yml).

```sh
lake build SquarePacking.CubePacking.Sixteen
bash verification/external/sixteen/verify.sh all
for test in near tilted centres corners incidence; do
  python3 -IBu "verification/external/side-three/$test.py" || exit 1
done
python3 -IBu verification/external/sixteen/local/run.py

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

Start with [`minimumSide_sixteen_of_checks`](../../../SquarePacking/CubePacking/Sixteen.lean). It uses the [shared path, vertex and cover checks](../side-three/README.md#continuous-reductions) and three families specific to 16 cubes. [OwnershipChecks](../../../SquarePacking/CubePacking/Sixteen/Ownership.lean), [BoardChecks](../../../SquarePacking/CubePacking/Sixteen/Board.lean) and [RowChecks](../../../SquarePacking/CubePacking/Sixteen/Checks.lean) supply the four inputs of the more general `minimumSide_sixteen_of_geometry`. The [interval and deletion theorems](../../../SquarePacking/CubePacking/Sixteen.lean) use the same inputs. The external searches are part of the computer-assisted argument. The Lean theorems remain conditional on their mathematical specifications.

| Input | Statement used by Lean | Where the mathematics enters |
| --- | --- | --- |
| `OwnerReduction` | A separated strict packing admits a translation and signed view in which all twelve midpoints and six face centres have owners. Only edges 7 and 10 share a tile, which owns at most one face centre. | [Separation and midpoint count](ownership.md) · [Actual tile and mark definitions](../../../SquarePacking/CubePacking/Sixteen/Face.lean) |
| `FaceTests` | The repeated owner has a face centre. Single-tile width tests and the forbidden points supplied by neighboring tiles exclude off-face centres. | [Zero-centre and off-face arguments](common-face.md#which-face-centre-belongs-to-the-repeated-owner) |
| `AssignmentRules` | Actual owners, ordinary corner patches, directed rectangles, grouped triples and face assignments realize choices obeying the incidence and charge conditions. | [Local rules and labels](common-face.md#from-the-face-count-to-194-patterns) · [Definition of a realization](../../../SquarePacking/CubePacking/Sixteen/Assignments.lean) |
| `LocalTests` | The recorded geometric obstructions apply to the corresponding families in both signed views. Forced-point tests specify a shared set of probes, while rectangle tests obstruct a face assignment. | [All row numbers and their tests](common-face.md#the-two-branches) · [Geometric hypotheses](../../../SquarePacking/CubePacking/Sixteen/Geometry.lean) |

Lean uses disjointness to identify the other marks missed by the repeated tile. It eliminates the five wrong faces and proves that the convex hull of the two midpoints and the remaining centre lies in the tile. Independently of all four inputs, the kernel checks the incidence arithmetic, coverage of the case table, the 194 distinct representatives, their reflected entries, and the sizes of the two branches. For the four short-reach rows Lean identifies the three ordinary corner patches, the relevant rectangles, and every midpoint and face centre belonging to the edge-0 tile. It then applies the two local reach tests to those actual tiles and uses their disjointness. The other five-point collision also uses disjointness in Lean. [Face and triangle](../../../SquarePacking/CubePacking/Sixteen/Face.lean) · [Geometric assignments](../../../SquarePacking/CubePacking/Sixteen/Assignments.lean) · [Incidence rules](../../../SquarePacking/CubePacking/Sixteen/Incidence.lean) · [Kernel census](../../../SquarePacking/CubePacking/Sixteen/Cases.lean) · [Case table](../../../SquarePacking/CubePacking/Sixteen/Table.lean)

### From a separated packing to the owner maps

[Position](../../../SquarePacking/CubePacking/Sixteen/Position.lean) chooses one translation simultaneously for all thousandth-lattice points and proves the light and midpoint budgets. [Seven](../../../SquarePacking/CubePacking/Sixteen/Seven.lean) eliminates seven missed tiles. [Roles](../../../SquarePacking/CubePacking/Sixteen/Roles.lean) constructs a role for every tile when at most five miss and sums the costs over all six faces. [Charges](../../../SquarePacking/CubePacking/Sixteen/Charges.lean) proves the capacity bound from its four local exclusions and the common-curve contradiction from the arc conditions. [Ownership](../../../SquarePacking/CubePacking/Sixteen/Ownership.lean) constructs the midpoint and face maps by equality in the counts.

[Balance](../../../SquarePacking/CubePacking/Sixteen/Balance.lean) bounds the cost of groups and pairs and proves equality for each tile. The reduction then uses these checks.

- **Six misses.** [Natural incidence](../../../SquarePacking/CubePacking/Sixteen/Natural.lean) supplies a distinct midpoint and a corresponding shifted mark for each [face-free tile](../../../SquarePacking/CubePacking/Sixteen/Six.lean). [Isolated](../../../SquarePacking/CubePacking/Sixteen/Isolated.lean) proves the full-corner exclusion. [Six-miss assignments](local/six.py) and [face and edge choices](local/routing.py) check the three branches. [Midpoint inputs](local/inputs.py) and [two-arrow inputs](local/arrows.py) match their geometric tests.
- **Face capacity and equality.** [The charge enumeration](local/boards.py) checks every excess and the common-face deficit. [Double](../../../SquarePacking/CubePacking/Sixteen/Double.lean) proves the four symmetry types and the opposite-edge convexity and saturation argument. The skew and antipodal cases use seven single-tile searches each.
- **Four misses.** The [independent census](local/boards.py) agrees on all 1,373 layouts. [Paired tiles](local/four.py) checks the initial and propagated inputs. For the 77 single-face layouts [successor enumeration](local/cycles.py) checks every possible nonempty closed set of transfers. [Arcs](../../../SquarePacking/CubePacking/Sixteen/Arcs.lean) proves the world-coordinate join and applies the least-parameter contradiction.
- **Five misses.** The charge enumeration also reconstructs 1,482 layouts without a face centre in the repeated tile and 1,648 with one. [Faces](local/faces.py) checks the eight half-wing cases and 529 positive side-face cases. [Board](../../../SquarePacking/CubePacking/Sixteen/Board.lean) uses disjointness to produce the forbidden sets in these tests. [Reading](../../../SquarePacking/CubePacking/Sixteen/Reading.lean) obtains the budgets and six charges from the same labelled allocation and proves legality for the common-face census.

### Local point lists

[The reduction runner](local/run.py) compiles temporary copies of the C++ initializers to [read the actual point arrays](local/arrays.py) in integer thousandths. It compares the inputs at the root in all eight sign choices. The ordinary replay compiles the original programs and runs the subdivisions to completion. Both steps are needed. An inconclusive width attempt leaves its row live.

[The owner-based validator](local/points.py) constructs the prescribed and forbidden sets in a single signed view per call. Averages use marks of one tile. It runs on all 172 paired layouts and during the searches on the 32 survivors. [Side checks](local/sides.py) verify the later pairs, one- and two-neighbor alternatives, and the eleven probes for case 19. [Conflicts](../../../SquarePacking/CubePacking/Sixteen/Conflicts.lean) and [Checks](../../../SquarePacking/CubePacking/Sixteen/Checks.lean) turn the resulting shared points, blocked segments and curve transfers into contradictions in both views.

The [edge and face estimates](local/bounds.py), [grouped vertex and rotation bounds](local/vertex.py), [chord and patch estimates](local/extensions.py) and [curve inequalities](local/curves.py) use rational coefficients over arbitrary real variables. Each implication requires a nonempty domain and an unsatisfiable counterexample query. [Relays](local/relays.py) compares the ordinary, mixed and grouped point implications with the interval inputs.

### Verification boundary

The replays check the finite alternatives, geometric inequalities and interval searches outside the kernel. They do not install Lean instances or convert the outputs to proof terms. In particular, the correspondence between the normalized coordinates used by a checker and the geometric hypotheses of the Lean theorem is part of the external argument. The [ownership guide](ownership.md), [case index](common-face.md) and [interval conventions](intervals.md) describe those correspondences. A successful output comparison alone only reproduces a computation.
