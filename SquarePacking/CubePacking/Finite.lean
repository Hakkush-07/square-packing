module

public import SquarePacking.CubePacking.GridCover
public import SquarePacking.CubePacking.Nineteen
public import SquarePacking.CubePacking.Seventeen
public import SquarePacking.CubePacking.Sixteen
public import SquarePacking.CubePacking.SmallCounts
public import SquarePacking.CubePacking.SquareSections
public import SquarePacking.CubePacking.TwentyTwo

/-! # Finite cube packing

Each side-three proof can be built separately.

* `SmallCounts` proves the exact sides for two through ten cubes and
  lower bounds for twelve cubes and the first cube beyond a grid.
* `Geometry` contains frames, sections, chords and the diamond of edge midpoints.
* `SideThree` contains the 42 marks, their budget and the corner geometry.
* `TwentyTwo` uses 21 unweighted marks. `Nineteen` uses the 42-mark budget
  and also proves the 43-mark variant illustrated in the animation.
* `Seventeen` contains the extra face and edge tests and the resolution traces.
* `Sixteen` derives the owner maps, the 194 common-face cases and the
  interval through 27 from the normalized path, assignment and geometric checks.
* `SquareSections` extracts twenty simultaneous squares from 114 cubes below side five
  under the one-cube area and square inequality.

The 19-cube theorem uses an orientation cover. The 17-cube theorem also
uses additional finite certificates and geometric inputs. The 22-cube
proof is unconditional. For sides 4 through 8, the input to
`GridPlanes.minimumSide_eq_of_cover` is a finite rational subdivision.
-/
