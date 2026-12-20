module

public import SquarePacking.WastedSpace.TiltScales.GridEnergy
public import SquarePacking.WastedSpace.TiltScales.Simultaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forcing two populations above an integer grid
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

open TiltScales

/-- A surplus or off-slit uncovered area comparable with Lr forces both
populations. The constants are uniform in the distance r to the grid. -/
theorem tilt_populations_of_grid_gain {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let L := (k : ℝ) + r
      let x := L ^ (1 / 5 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 3 →
      δ * L * r ≤ (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 2 →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨D, hD, grid⟩ := grid_energy_balance
  let B := 2 * D * C / δ
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, hX, pair⟩ :=
    populations_of_energy hC (show 0 < δ / 16 by positivity) B
  refine ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, hX, ?_⟩
  intro k n r hk hr half P L x large waste gain
  have hl : 1 ≤ L :=
    (show (1 : ℝ) ≤ k by exact_mod_cast hk).trans (le_add_of_nonneg_right hr.le)
  have lp := zero_lt_one.trans_le hl
  have xp := hX.trans_le large
  have hL : L = x ^ 5 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  apply pair P hl large waste
  have bound := gain.trans (grid hr.le half (show 0 < B / x ^ 2 by positivity) P)
  have low : D * r * P.waste / (B / x ^ 2) ≤ δ * L * r / 2 := by
    calc
      _ ≤ D * r * (C * x ^ 3) / (B / x ^ 2) := by gcongr
      _ = δ * L * r / 2 := by rw [hL]; unfold B; field_simp
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg lp.le
    (show 0 ≤ integerDistance L from abs_nonneg _)))
  apply le_of_mul_le_mul_left _ hr
  linarith only [bound, low]

theorem TiltScales.grid_surplus {k n : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hr : 0 < r) (half : r ≤ 1 / 2) (P : Packing (Fin n) (k + r) (k + r))
    (low : P.waste ≤ ((k : ℝ) + r) * r) :
    1 / 2 * ((k : ℝ) + r) * r ≤ (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 2 := by
  have h : r ≤ (k : ℝ) := half.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (by exact_mod_cast hk))
  rw [Packing.waste, Fintype.card_fin] at low
  linarith only [low, mul_le_mul_of_nonneg_right h hr.le,
    show 0 ≤ AboveInt.nonSlitWaste P r from ENNReal.toReal_nonneg]

/-- Both counts hold uniformly for r up to 1/2 when the waste is at most
Lr. Under the stated waste bound this includes the full range C L^(-2/5) ≤ r. -/
theorem tilt_populations_above_grid {C : ℝ} (hC : 0 < C) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let L := (k : ℝ) + r
      let x := L ^ (1 / 5 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 3 → P.waste ≤ L * r →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, hX, pair⟩ :=
    tilt_populations_of_grid_gain hC (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, hX, ?_⟩
  intro k n r hk hr half P L x large waste low
  exact pair hk hr half P large waste (grid_surplus hk hr half P low)

end SquarePacking.WastedSpace
