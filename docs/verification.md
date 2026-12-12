# Verifying the results

[Project overview](../README.md) · [Lean library](lean.md) · [Finite cube results](../results/finite-cube-packing.md) · [Continuous integration](../.github/workflows/verify.yml)

The [results pages](../README.md#results) state the mathematical conclusions. This guide describes how to check the different parts of a proof. For example, the [17-cube argument](../results/finite-cube-packing.md#seventeen-cubes-and-the-42-marks) uses geometry, computer searches and a Lean proof. The [Lean statement](../SquarePacking/CubePacking/Seventeen.lean#L51) takes four geometric inputs in addition to the [six certificate hypotheses](../SquarePacking/CubePacking/Seventeen.lean#L24) declared above it. Checking axioms alone cannot tell you which inputs a theorem takes.

| Example | What Lean proves | Other evidence or inputs |
|---|---|---|
| [Half-integer growth](../SquarePacking/WastedSpace.lean#L32) | Lower bound with exponent $3/5$ | The matching upper bound comes from the constructions cited in the paper. |
| [Sharp $25/4$ minimum](../results/square-packing.md#how-little-can-half-a-unit-cost) | Measure counting, local region reduction, rectangle bounds, sharpness and enlargement from the indicated density estimates | [Six finite measures and periodic fields](#finite-squares-and-half-integer-rectangles). The paper derives coverage and the single-shift estimate from the checks. |
| [Grid comparison](../results/square-packing.md#when-can-a-packing-beat-the-grid) | Strict waste above five and the exact threshold from the finite inequalities | Twelve local measures and [32 cited bounds](../verification/external/square-packing/data/survey.csv) |
| [Göbel packings](../results/square-packing.md#local-optimality-of-staircase-packings) | Row selection, local obstruction with layers and endpoint rigidity on the selected tiles | No computation. The [paper](../papers/thirteen-squares-that-prevent-compression.pdf) also gives the construction, sliding and exceptional motion. |
| [Two-face transfer](../SquarePacking/CubePacking/Transfer.lean) | The orientation check implies the finite deletion bound and the real-side waste comparison. The cap estimate is analytic. | [Exact integer check](../verification/external/two-face/README.md) |
| [Six-face transfer](../SquarePacking/CubePacking/SixFace.lean) | Each accepted tree implies the corresponding wall estimate and deletion bound. | [Two rational checks](../verification/external/six-face/README.md) |
| [22 cubes](../results/finite-cube-packing.md#why-22-cubes-need-side-three) | Exact minimum side three via the [21-point argument](../SquarePacking/Piercing/Finite.lean) | None |
| [19 cubes](../results/finite-cube-packing.md#why-19-cubes-need-side-three) | The orientation cover implies the [42-mark budget](../SquarePacking/CubePacking/SideThree/Weight.lean) and the minimum side. | [Orientation subdivision](../verification/external/side-three-covers/README.md) |
| [Small cube counts](../results/finite-cube-packing.md#small-counts-and-the-first-cube-beyond-a-grid) | Exact sides for 2–10 cubes and lower bounds for 12, 28 and 65 | Lean checks both the [two-layer packing and the lower bounds](../SquarePacking/CubePacking/SmallCounts.lean). |
| [Piercing and unavoidable sets](../results/unavoidable-sets.md) | The jump from 8 to 11, larger grid bounds, packing transfers and the finite and periodic characterizations of density | Two other results use external checks. The fractional side-three bound uses the orientation check for 19 cubes. The [side-two centre theorem through dimension seven](../SquarePacking/Piercing/Center.lean#L28) inherits the two cover hypotheses. |
| [Planar piercing](../results/piercing-density.md#piercing-unit-squares-in-the-plane) | $\rho_2=2/\sqrt3$, the integer-side interior limit, finite bounds and [periodic uniqueness](../SquarePacking/Piercing/Planar.lean#L59) | Lean constructs the [periodic faces](../SquarePacking/Piercing/Planar.lean#L24), proves the induced Euler inequality and verifies the triangle estimates. No external calculations are needed. |
| [Weighted planes at sides 4–8](../results/finite-cube-packing.md#weighted-parallel-planes) | A rational cover for a given side implies its entire interval of exact minimum sides | The [external C++ verifier](../verification/external/weighted-planes/README.md) checks the five finite covers. These results are computer-assisted. |
| [Two hypercubes through dimension seven](../results/hypercube-packing.md#two-cubes-through-dimension-seven) | Two finite covers imply the centre theorem and $s_d(n)=2$ for $1\le d\le7$ and $2\le n\le 2^d$ | [Two C++ programs](../verification/external/dimension-seven/README.md) check the allocation and simplex covers. The [uniform bound in all dimensions](../SquarePacking/HypercubePacking/CommonBall.lean#L156) needs neither input. |
| [17 cubes](../results/finite-cube-packing.md#scope-of-verification) | Counting, resolution traces and the deduction of the interval $17\le n\le27$ from the geometric and finite inputs | [Five subdivisions](../verification/external/side-three-covers/README.md), [oblique certificates](../verification/external/oblique/README.md), [four groups of searches](../verification/external/side-three/README.md) and accompanying mathematical arguments |
| [Cubic waste](../results/cubic-asymptotics.md#wasted-volume-at-real-side-lengths) | Upper bound with exponent $3/2$ at every real side $L\ge1$ | The matching lower estimate uses a boundary phase inequality still assumed in Lean. |

## Lean proofs

Run the commands from the repository root with [Elan](https://lean-lang.org/install/). The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin the dependencies.

```sh
lean --run verification/Imports.lean
lake exe cache get
lake build
lake env lean verification/Axioms.lean
lake env lean verification/Signatures.lean
lake env bash verification/replay.sh
```

- [Imports.lean](../verification/Imports.lean) reads the source headers. It checks that the root reaches every project module and that the finite transfer proofs and certificate checkers retain their [independent builds](lean.md#following-the-two-cube-transfers). It also checks which side-three subdivisions the 19- and 22-cube proofs can import.
- [Axioms.lean](../verification/Axioms.lean) checks the axiom dependencies of selected theorems against the expected lists.
- [Signatures.lean](../verification/Signatures.lean) uses representative public theorems with their advertised inputs. An added assumption would break the corresponding example.
- [replay.sh](../verification/replay.sh) replays the project modules and the vendored planar staircase modules through Lean’s kernel in fresh processes.

For a smaller build, use `lake build SquarePacking.CubePacking.Finite` for the finite cube results or `lake build SquarePacking.CubePacking.GridCover` for the weighted-plane reduction alone. The [piercing library](../SquarePacking/Piercing.lean) builds with `lake build SquarePacking.Piercing`. The following targets check individual results.

```sh
lake build SquarePacking.Finite
lake build SquarePacking.Piercing.Eleven
lake build SquarePacking.Piercing.Steps
lake build SquarePacking.Piercing.Planar
lake build SquarePacking.CubePacking.SmallCounts
```

## External computation

The programs below run separately from the kernel. For each mixed proof, check both the Lean deduction and the external inputs it names. The compiled Lean programs use the same arithmetic definitions as the proofs. Their exit status records the result of an execution. It adds no theorem, axiom or global instance to the library.

### Finite squares and half-integer rectangles

Use Bash, Python 3.10+ and a C++17 compiler with signed `__int128` and the undefined-behavior sanitizer. The [checker](../verification/external/square-packing/README.md) reads rational witnesses without downloading data or running a solver. For the full external calculation run

```sh
bash verification/external/square-packing/verify.sh
```

| To check | Run after `dir=verification/external/square-packing` |
| --- | --- |
| $P(6.5)=36$ | `bash "$dir/verify.sh" finite --n 37` |
| $W(k+1/2)\ge25/4$ for all $k\ge6$ | `bash "$dir/verify.sh" finite --n 37 51 67 85 105 127` and `bash "$dir/verify.sh" half` |
| The finer rectangle bound and $1/(84L)$ gain | `bash "$dir/verify.sh" rectangles` |
| All strict finite endpoints | `bash "$dir/verify.sh" finite` |

[Measure.lean](../SquarePacking/Finite/Measure.lean) converts a covering measure with mass below $n$ into $s(n)>L$. [Periodic.lean](../SquarePacking/Finite/Periodic.lean) reduces a general tile to the center, a wall or a corner. The two arrays supply the mass budgets and local coverage. The enlargement proof uses a [single-shift estimate](../SquarePacking/Finite/Envelope.lean) obtained by integrating the wall envelope in [Section 6](../papers/how-little-can-half-a-unit-cost.pdf#page=6).

Both implementations export the finite counts, scaled sides and input flags. Compare them from the repository root in Bash.

```sh
set -o pipefail
dir=verification/external/square-packing
python3 "$dir/verify.py" inputs | diff -u "$dir/inputs.txt" -
lake build SquarePacking.Finite.Endpoints
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

The comparison checks agreement of the 47 input rows. The [grid deduction](../SquarePacking/Finite/Grid.lean) uses 12 local measures and 32 lower bounds cited in the [survey extract](../verification/external/square-packing/data/survey.csv). Their original proofs are outside this replay. The remaining three local measures serve the half-integer results.

### Finite transfers from the plane

```sh
lake build SquarePacking.CubePacking.Transfer SquarePacking.CubePacking.WastedVolume
lake exe checkTwoFace

lake build SquarePacking.CubePacking.SixFace
lake exe checkSixFace
```

The [two-face checker](../verification/external/two-face/README.md) tests `Dichotomy.Covered` by recursive subdivision. The [six-face checker](../verification/external/six-face/README.md) validates one tree for each `SixFace.Replay` hypothesis. Lean proves the implications for all real orientations. The general hypercube comparison with an unspecified positive constant is independent of these computations.

### Side three

For **19 cubes** only the orientation subdivision is needed. For **17 cubes** use all five subdivisions, the oblique coefficients and the four groups of geometric searches. For **22 cubes** the Lean proof suffices.

```sh
# 19 cubes
bash verification/external/side-three-covers/verify.sh orientation

# 17 cubes, including the orientation check above
bash verification/external/side-three-covers/verify.sh
bash verification/external/oblique/verify.sh
```

The [subdivision guide](../verification/external/side-three-covers/README.md) maps each text witness to a Lean predicate. The [oblique checker](../verification/external/oblique/README.md) evaluates polynomial identities and coefficient bounds. The remaining four groups use the [geometric search guide](../verification/external/side-three/README.md), which lists the thirteen programs, their inputs and expected counts. Use Bash, C++17 with signed `__int128` and the undefined-behaviour sanitizer, and Python 3.9+ for the full run.

```sh
bash verification/external/side-three/verify.sh
```

CI runs the four groups independently. The [Lean statements](../results/finite-cube-packing.md#scope-of-verification) retain the geometric hypotheses. An exact match of the traversal counts checks reproducibility. It cannot verify the reduction from all admissible cubes to the tested cases.

### Weighted planes

Run the [weighted-plane verifier](../verification/external/weighted-planes/README.md) with Bash and a C++17 compiler supporting signed `__int128` and the undefined-behaviour sanitizer.

```sh
bash verification/external/weighted-planes/verify.sh
```

To check that the supplied weights, first counts and search boxes agree with the Lean definitions, build the Lean module and compare the export in Bash.

```sh
set -o pipefail
dir=verification/external/weighted-planes
lake build SquarePacking.CubePacking.GridCover
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

A clean comparison prints no differences. The [workflow](../.github/workflows/verify.yml) runs the external traversal in its own job and the input comparison in the Lean job. The C++ run contributes to the mathematical argument for these five cases. It does not produce a Lean proof term.

### Dimension seven

The [two-cube theorem](../SquarePacking/HypercubePacking/Seven.lean#L39) takes `Seven.AllocationCover` and `Seven.SimplexCover` as hypotheses. Lean proves that all the closed cells cover the required domains and that their vertex estimates suffice. The C++ programs perform the two traversals, including the outward-rounded arithmetic on the simplex vertices.

Run the [dimension-seven checks](../verification/external/dimension-seven/README.md) in Bash with the same compiler requirements as for weighted planes.

```sh
set -o pipefail
dir=verification/external/dimension-seven
lake build SquarePacking.HypercubePacking.Seven
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
bash "$dir/verify.sh"
```

The input comparison covers the allocation parameters, the 42 initial vertices, the depth budget and the quadratic factor. CI compares both implementations to the same [input file](../verification/external/dimension-seven/inputs.txt). The [arithmetic guide](../verification/external/dimension-seven/arithmetic.md) explains how the C++ leaf tests bound the expressions in Lean.

## Checking a side-three result on its own

Each result has its own import. For instance, `lake build SquarePacking.CubePacking.Nineteen` checks the 19-cube deduction without building the 17-cube assignment proof. Run the orientation check above for its finite input. Use [`SquarePacking.CubePacking.Finite`](../SquarePacking/CubePacking/Finite.lean) for all the finite Lean results together.

| Entry module under `SquarePacking.CubePacking` | Argument | Additional input |
| --- | --- | --- |
| [`TwentyTwo`](../SquarePacking/CubePacking/TwentyTwo.lean) | 21 points pierce every closed tile | None |
| [`Nineteen`](../SquarePacking/CubePacking/Nineteen.lean) | 42 marks of total weight 54 and a 43-mark variant | [Orientation cover](../verification/external/side-three-covers/README.md) |
| [`Seventeen`](../SquarePacking/CubePacking/Seventeen.lean) | Classification of tiles missing the edge midpoints and elimination of assignments | [Finite covers, oblique coefficients, `MotionTest` and `FiveGeometry`](../results/finite-cube-packing.md#scope-of-verification) |

The [geometry modules](../SquarePacking/CubePacking/Geometry/) prove statements about orthogonal frames, disks and chords. [SideThree](../SquarePacking/CubePacking/SideThree/) contains the shared marks and their incidence estimates. A declaration’s namespace can differ from its import path. For instance, `SquarePacking.CubePacking.Seventeen.three_le_weight` belongs to [`SideThree.Classification`](../SquarePacking/CubePacking/SideThree/Classification.lean#L98). Its proof applies to a single closed tile.

## Optional generators

The [generator guide](../verification/generators/README.md) lists scripts that produce suggested subdivisions and resolution traces. The verification commands above check the subdivisions and coefficients. The Lean build checks the resolution traces. Running the generators replaces those files and is unnecessary for reproducing the proofs.
