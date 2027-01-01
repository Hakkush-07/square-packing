module

public import SquarePacking.Deficiency.Basic
public import SquarePacking.Transport.SectionGeometry

/-! # The packing count when both sides must decrease

The strict count is attained in a single smaller rectangle. At an integer
square it agrees with the count defining grid deficiency.
-/

@[expose] public section
noncomputable section

namespace SquarePacking

/-- Reflect the entire packing across the diagonal, interchanging the side lengths. -/
def Packing.swapAxes {ι : Type*} {a b : ℝ} (P : Packing ι a b) : Packing ι b a where
  tile i := (P.tile i).swapAxes
  contained i p hp := by
    rw [UnitSquare.closedTile_swapAxes] at hp
    exact ⟨(P.contained i hp).2, (P.contained i hp).1⟩
  disjoint i j hij := by
    simp only [UnitSquare.openTile_swapAxes]
    exact Disjoint.preimage _ (P.disjoint hij)

/-- Some smaller rectangle holds the tiles, with both inequalities strict. -/
def FitsStrictRectangle (a b : ℝ) (n : ℕ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ x < a ∧ 0 ≤ y ∧ y < b ∧ Nonempty (Packing (Fin n) x y)

/-- The largest count `ν(a,b)` attained with both side lengths strictly smaller. -/
def strictRectPackingNumber (a b : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (FitsStrictRectangle a b) (packingNumber a b)

variable {a b x y : ℝ}

theorem strictRectPackingNumber_attained (ha : 0 < a) (hb : 0 < b) :
    FitsStrictRectangle a b (strictRectPackingNumber a b) := by
  classical
  exact Nat.findGreatest_spec (P := FitsStrictRectangle a b)
    (packingNumber_mono ha.le hb.le ha.le hb.le)
    ⟨0, 0, le_rfl, ha, le_rfl, hb, packingNumber_attained 0 0⟩

theorem packingNumber_le_strictRect (hx : 0 ≤ x) (hxa : x < a) (hy : 0 ≤ y) (hyb : y < b) :
    packingNumber x y ≤ strictRectPackingNumber a b := by
  classical
  exact Nat.le_findGreatest (P := FitsStrictRectangle a b)
    (packingNumber_mono (hx.trans hxa.le) (hy.trans hyb.le) hxa.le hyb.le)
    ⟨x, y, hx, hxa, hy, hyb, packingNumber_attained x y⟩

theorem strictRectPackingNumber_lt_area (ha : 0 < a) (hb : 0 < b) :
    (strictRectPackingNumber a b : ℝ) < a * b := by
  obtain ⟨x, y, hx, hxa, hy, hyb, ⟨P⟩⟩ := strictRectPackingNumber_attained ha hb
  have area := P.card_le_area hx hy
  rw [Fintype.card_fin] at area
  exact area.trans_lt ((mul_le_mul_of_nonneg_right hxa.le hy).trans_lt
    (mul_lt_mul_of_pos_left hyb ha))

/-- If a grid leaves at most one unit of area in the target rectangle, even
equality excludes an extra tile because the actual container is smaller. -/
theorem strictRectPackingNumber_eq_grid {m n : ℕ} (hm : (m : ℝ) < a) (hn : (n : ℝ) < b)
    (area : a * b ≤ (m : ℝ) * n + 1) : strictRectPackingNumber a b = m * n := by
  have lt := (strictRectPackingNumber_lt_area ((Nat.cast_nonneg m).trans_lt hm)
    ((Nat.cast_nonneg n).trans_lt hn)).trans_le area
  apply le_antisymm
  · exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  · simpa using packingNumber_le_strictRect (Nat.cast_nonneg m) hm (Nat.cast_nonneg n) hn

theorem strictRectPackingNumber_integer_square {k : ℕ} (hk : 0 < k) :
    strictRectPackingNumber k k = strictPackingNumber k := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_antisymm
  · obtain ⟨x, y, hx, hxa, _, hyb, ⟨P⟩⟩ := strictRectPackingNumber_attained pos pos
    have Q := P.enlarge (le_max_left x y) (le_max_right x y)
    simpa using Q.card_le_strictPackingNumber (hx.trans (le_max_left ..)) (max_lt hxa hyb)
  · obtain ⟨hx, P⟩ := minimumSide_attained (strictPackingNumber k)
    have lt := minimumSide_strictPackingNumber hk
    exact ((nonempty_packing_iff hx hx).mp P).trans (packingNumber_le_strictRect hx lt hx lt)

end SquarePacking
