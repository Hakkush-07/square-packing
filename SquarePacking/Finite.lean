module

public import SquarePacking.Finite.Narrow
public import SquarePacking.Finite.Patches
public import SquarePacking.Finite.Goebel.Motion
public import SquarePacking.Finite.Goebel.Sharp
public import SquarePacking.Finite.Goebel.Composition
public import SquarePacking.Finite.Goebel.Cutoffs
public import SquarePacking.Finite.Goebel.Savings
public import SquarePacking.Finite.Goebel.Ring
public import SquarePacking.Finite.Diamonds
public import SquarePacking.Finite.Grid
public import SquarePacking.Finite.HalfIntegers
public import SquarePacking.Finite.SixDeletions
public import SquarePacking.Finite.SevenDeletions

/-! # Finite square packing

The half-integer and grid estimates take explicit measure inputs.
The six-deletion result also permits mass on tile boundaries after strict
enlargement. The eight seven-deletion boards use one-sided boundary
charges, projection selectors and compensation at side eleven.
The local obstruction for Göbel packings is a separate geometric proof.
Two tilted bands and an upright grid give side bounds for every tile count.
The one-extra-tile lower bounds show both uniform exponents are sharp.
The four-block construction gives separate finite comparisons.
All three Göbel families admit strict improvement from side 100 on.
Finite packing inputs give the three common cutoffs and the sharper
standard-strip cutoffs for all extensions.
The family counts and uniform waste bound give the half-unit saving.
The ring construction and mark-count argument concern prescribed cells.
For widths below two, the height test uses three local tile inequalities.
The upright–diamond estimates assume the geometric transition bounds.
-/
