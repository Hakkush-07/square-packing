module

public import SquarePacking.Piercing.Planar.Charge.Negative

/-! # Charge bounds from the area and longest side

The lower threshold increases with the squared length. Checking it at
the longest side suffices for all three charges. The upper threshold
then gives a positive contribution from the longest side when active.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

variable {a b c t A : ℝ}

theorem charge_nonneg_of_longest_area (htc : t ≤ c) (hA : 0 < A) (h : Heron a b t A)
    (hl : nonnegThreshold (c ^ 2 - 1) ≤ A) : 0 ≤ charge t (sideHeight t a b A) := by
  by_cases ht : 1 < t ∧ t ≤ 1.2
  · apply charge_nonneg_of_heron ht.1 ht.2 hA h
    unfold nonnegThreshold at hl ⊢
    linarith only [hl, pow_le_pow_left₀ (zero_le_one.trans ht.1.le) htc 2]
  · simp [charge, ht]

theorem triangleCharge_nonneg_of_area (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 0 < A) (h : Heron a b c A) (hl : nonnegThreshold (c ^ 2 - 1) ≤ A) :
    0 ≤ triangleCharge a b c A :=
  add_nonneg (add_nonneg (charge_nonneg_of_longest_area (hab.trans hbc) hA h.rotate hl)
    (charge_nonneg_of_longest_area hbc hA h.swap_last hl))
    (charge_nonneg_of_longest_area le_rfl hA h hl)

theorem triangleCharge_ge_of_area (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 1 < c) (hC : c ≤ 1.2) (hA : 0 < A) (h : Heron a b c A)
    (hl : positiveThreshold (c ^ 2 - 1) ≤ A) : 1 / 80 ≤ triangleCharge a b c A := by
  have hm : nonnegThreshold (c ^ 2 - 1) ≤ A := by
    unfold positiveThreshold at hl
    unfold nonnegThreshold
    nlinarith only [hl, hc]
  rw [triangleCharge, charge_eq_of_heron hc hC hA h hl]
  exact le_add_of_nonneg_left (add_nonneg
    (charge_nonneg_of_longest_area (hab.trans hbc) hA h.rotate hm)
    (charge_nonneg_of_longest_area hbc hA h.swap_last hm))

theorem triangleCharge_eq_zero_of_short (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    triangleCharge a b c A = 0 := by
  simp [triangleCharge, charge, (hab.trans (hbc.trans hc)).not_gt, (hbc.trans hc).not_gt,
    hc.not_gt]

end SquarePacking.Piercing.Planar
