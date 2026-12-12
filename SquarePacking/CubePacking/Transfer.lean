module

public import SquarePacking.CubePacking.Dichotomy
public import SquarePacking.CubePacking.Transfer.SmallBox

/-! # Finite deletion bounds from two opposite faces

The central slab estimate combines the two wall scores. Side two uses
the middle section separately. This proof also supplies the dichotomy
used to compare wasted volumes at real side lengths.
-/

public section
namespace SquarePacking.CubePacking

/-- The exact transfer for all integer sides at least two, given the single-cube dichotomy. -/
theorem cStar_transfer_of_dichotomy (H : BoundaryDichotomy) {k : ℕ} (hk : 2 ≤ k) :
    (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k := by
  rcases eq_or_lt_of_le hk with rfl | h
  · exact cStar_transfer_two
  · exact cStar_transfer_of_local h (H.localEstimates h)

/-- The exact planar-to-cubic deletion bound. Natural-number division takes the floor. -/
theorem cStar_transfer (cover : Dichotomy.Covered) {k : ℕ} (hk : 2 ≤ k) :
    (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k :=
  cStar_transfer_of_dichotomy (boundaryDichotomy cover) hk

end SquarePacking.CubePacking
