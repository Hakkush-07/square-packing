module

public import SquarePacking.Finite.Narrow
public import SquarePacking.Finite.Patches
public import SquarePacking.Finite.Goebel.Motion
public import SquarePacking.Finite.Goebel.Sharp
public import SquarePacking.Finite.Goebel.HalfUnit
public import SquarePacking.Finite.Goebel.Compression
public import SquarePacking.Finite.Goebel.NearIntegers
public import SquarePacking.Finite.Goebel.Composition
public import SquarePacking.Finite.Goebel.Cutoffs
public import SquarePacking.Finite.Goebel.Savings
public import SquarePacking.Finite.Goebel.Ring
public import SquarePacking.Finite.GridCutoffs
public import SquarePacking.Finite.Interpolation
public import SquarePacking.Finite.FiveUnits
public import SquarePacking.Finite.Interpolation.Ceiling
public import SquarePacking.Finite.Growth.Refinements
public import SquarePacking.Finite.Simple.Comparison
public import SquarePacking.Finite.TiltedRows.Envelope
public import SquarePacking.Finite.Diamonds
public import SquarePacking.Finite.Grid
public import SquarePacking.Finite.GridIntervals
public import SquarePacking.Finite.HalfIntegers
public import SquarePacking.Finite.SixDeletions
public import SquarePacking.Finite.SixDeletions.Shortened
public import SquarePacking.Finite.SevenDeletions
public import SquarePacking.Finite.EightDeletions
public import SquarePacking.Finite.NineDeletions

/-! # Finite square packing

The half-integer and grid estimates take explicit measure inputs.
The strict five-unit inequality rules out the first extra tile
through squared side k²+6 on rows 6–20 and from row 610 onward.
The six-deletion result also permits mass on tile boundaries after strict
enlargement. Two shortened boards give lower bounds for 43 and 58 tiles.
Tapered interpolation uses periodic covering measures to give bounds for
prescribed tile counts by an affine formula or any finite number of updates.
A tangent to the squared affine bound certifies an area correction for a
whole interval of counts. Weighted perimeter estimates give the five-unit
correction under explicit geometric and integral hypotheses. Further
chord and Fourier estimates yield a growing correction, while each
fixed periodic profile has an affine ceiling on its area savings.
An unweighted perimeter test and one extended profile complete a
three-term bound for every count from 36, with a comparison to T-180.
The eight seven-deletion boards use one-sided boundary
charges, projection selectors and compensation at side eleven.
Eight deletions use directional selectors and point credits at sides 17 and 18,
then reflected area and line measures at 19 through 21. The combined range
keeps the results at 13–16 and from 22 onward as inputs.
Nine deletions use eight selector replays, two transfers from side 25
and a cited range from 27 onwards.
The local obstruction for Göbel packings is a separate geometric proof.
Two tilted bands and an upright grid give side bounds for every tile count.
Finite strip layouts extend the half-unit estimate down to 1,948 tiles.
The additive gaps are uniform up to a fixed fraction short of the next grid.
One tilt suffices for all large grids at any fixed positive tolerance.
Tilted rows give explicit finite thresholds and an averaged count below
offset three fifths, with finite recipes and scalar estimates checked externally.
The four-block construction gives separate finite comparisons.
All three Göbel families admit strict improvement from side 100 on.
Finite packing inputs give the three common cutoffs and the sharper
standard-strip cutoffs for all extensions.
The family counts and uniform waste bound give the half-unit saving.
The ring construction and mark-count argument concern prescribed cells.
For widths below two, the height test uses three local tile inequalities.
The upright–diamond estimates assume the geometric transition bounds.
-/
