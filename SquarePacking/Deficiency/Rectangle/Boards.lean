module

public import SquarePacking.Deficiency.Rectangle.Basic
public import SquarePacking.Deficiency.WallSequence.Choose

/-! # Wall data for a rectangle shortened in width alone

Take a packing attaining the width-compressed count. All four wall costs
are measured on the enlarged square, even though the packing can use
the full height. Only the unpadded packing witnesses compression.
-/

public section

open Filter

namespace SquarePacking.Deficiency.Rectangle

open WallSequence

/-- The choices are uniform in the width. Adding upright rows preserves
the exact waste of the original packing. -/
theorem choose_wide {c : ℝ} (pc : 0 < c) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
      (horizontalDeficiency n k : ℝ) ≤ c * (k : ℝ) ^ (3 / 8 : ℝ) →
      ∃ p : Board c, p.r = r ∧ p.k = n ∧ p.height = k ∧ p.original.StrictlyCompressed ∧
        p.P.waste = horizontalDeficiency n k := by
  filter_upwards [choose_with pc r (fun {_ _ _ _} P _ => P.StrictlyCompressed),
    eventually_gt_atTop 0] with k make hk
  intro n le low
  obtain ⟨P, inside⟩ := compressedPackingNumber_attained (hk.trans_le le) k
  obtain ⟨_, Q, ext⟩ := square_extension P le
  have eq : Q.waste = horizontalDeficiency n k := by
    rw [ext.waste, horizontalDeficiency_real, Packing.waste, Fintype.card_fin]
  obtain ⟨p, hr, hw, ht, fits, waste⟩ := make P Q le ext inside (eq.le.trans low)
  exact ⟨p, hr, hw, ht, fits, waste.trans eq⟩

/-- Specialization to width compression at the diagonal. -/
theorem choose_horizontal {c : ℝ} (pc : 0 < c) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ) ≤ c →
      ∃ p : Board c, p.r = r ∧ p.k = k ∧ p.height = k ∧ p.original.StrictlyCompressed ∧
        p.P.waste = horizontalDeficiency k k := by
  filter_upwards [choose_wide pc r, eventually_gt_atTop 0] with k make hk
  exact fun low => make k le_rfl ((div_le_iff₀ (by positivity)).mp low)

end SquarePacking.Deficiency.Rectangle
