module

public import SquarePacking.Finite.Periodic

/-! # Integral counts and waste on half-integer rectangles -/

@[expose] public section

namespace SquarePacking.Finite

/-- The ceiling of half the sum occurs in the coarse field bound. -/
theorem rectangle_half_integer (field : HalfIntegerField) {k l : ℕ} (hk : 12 ≤ k) (hl : 12 ≤ l) :
    packingNumber (k + 1 / 2) (l + 1 / 2) ≤ k * l + (k + l + 1) / 2 - 6 := by
  obtain ⟨D, h⟩ := field k l hk hl
  have hm := Density.capacity_le_total (h.covers (coarse_gap hk) (coarse_gap hl))
  rw [h.total, budget_coarse] at hm
  have ht : 2 * packingNumber (k + 1 / 2) (l + 1 / 2) + 10 < 2 * (k * l) + k + l := by
    suffices 2 * (packingNumber (k + 1 / 2) (l + 1 / 2) : ℝ) + 10 <
        2 * ((k : ℝ) * l) + k + l by exact_mod_cast this
    linarith
  omega

/-- The finer mesh replaces the ceiling by a floor. -/
theorem rectangle_fine (field : FineField) {k l : ℕ} (hk : 16 ≤ k) (hl : 16 ≤ l) :
    packingNumber (k + 1 / 2) (l + 1 / 2) ≤ k * l + (k + l) / 2 - 6 := by
  obtain ⟨D, h⟩ := field k l hk hl
  have hm := Density.capacity_le_total (h.covers (fine_gap hk) (fine_gap hl))
  rw [h.total, budget_fine] at hm
  have ht : 2 * packingNumber (k + 1 / 2) (l + 1 / 2) + 11 < 2 * (k * l) + k + l := by
    suffices 2 * (packingNumber (k + 1 / 2) (l + 1 / 2) : ℝ) + 11 <
        2 * ((k : ℝ) * l) + k + l by exact_mod_cast this
    linarith
  omega

private theorem waste_quarters {k l n m : ℕ} (h : 4 * n + m ≤ 4 * (k * l) + 2 * (k + l) + 1) :
    (m : ℝ) / 4 ≤ (k + 1 / 2 : ℝ) * (l + 1 / 2) - n := by
  have hr : 4 * (n : ℝ) + m ≤ 4 * ((k : ℝ) * l) + 2 * (k + l) + 1 := by exact_mod_cast h
  linarith

theorem rectangle_waste (field : HalfIntegerField) {k l : ℕ} (hk : 12 ≤ k) (hl : 12 ≤ l) :
    (if (k + l) % 2 = 0 then (25 : ℝ) / 4 else 23 / 4) ≤
      (k + 1 / 2 : ℝ) * (l + 1 / 2) - packingNumber (k + 1 / 2) (l + 1 / 2) := by
  have hn := rectangle_half_integer field hk hl
  split
  · simpa using waste_quarters (k := k) (l := l) (n := packingNumber (k + 1 / 2) (l + 1 / 2))
      (m := 25) (by omega)
  · simpa using waste_quarters (k := k) (l := l) (n := packingNumber (k + 1 / 2) (l + 1 / 2))
      (m := 23) (by omega)

theorem rectangle_waste_fine (field : FineField) {k l : ℕ} (hk : 16 ≤ k) (hl : 16 ≤ l) :
    (if (k + l) % 2 = 0 then (25 : ℝ) / 4 else 27 / 4) ≤
      (k + 1 / 2 : ℝ) * (l + 1 / 2) - packingNumber (k + 1 / 2) (l + 1 / 2) := by
  have hn := rectangle_fine field hk hl
  split
  · simpa using waste_quarters (k := k) (l := l) (n := packingNumber (k + 1 / 2) (l + 1 / 2))
      (m := 25) (by omega)
  · simpa using waste_quarters (k := k) (l := l) (n := packingNumber (k + 1 / 2) (l + 1 / 2))
      (m := 27) (by omega)

end SquarePacking.Finite
