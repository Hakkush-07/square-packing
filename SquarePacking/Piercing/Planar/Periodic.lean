module

public import SquarePacking.Piercing.Planar.Periodic.Equality.Enlarge
public import SquarePacking.Piercing.Planar.Periodic.Equality.Lattice
public import SquarePacking.Piercing.Planar.Periodic.Equality.Minimal
public import SquarePacking.Piercing.Planar.Periodic.Equality.UnitEdges
public import SquarePacking.Piercing.Planar.Periodic.Faces.AreaBound
public import SquarePacking.Piercing.Planar.Periodic.Faces.FaceCount
public import SquarePacking.Piercing.Planar.Periodic.Graph.Euler

/-! # Periodic triangulations and sharpness

* Faces resolves cocircular ties, counts two faces per mark and bounds their total area.
* Graph proves the induced Euler inequality for the marks in any test square.
* Assembly orders the sides for the local score estimate.
* Equality handles arbitrary periods and recovers the unit triangular lattice.
-/
