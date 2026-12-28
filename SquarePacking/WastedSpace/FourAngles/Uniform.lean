module

public import SquarePacking.WastedSpace.FourAngles.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A uniform error for fractional parts bounded away from one -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- One constant and one threshold work for all r in [0,1-d]. -/
theorem uniform_upper {d : ℝ} (hd : 0 < d) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ r : ℝ, 0 ≤ r → r ≤ 1 - d →
      let L := (k : ℝ) + r
      orientationWaste 4 L ≤ coefficientAt r * L ^ (3 / 5 : ℝ) + C * L ^ (11 / 20 : ℝ) := by
  have ap := factor_pos hd
  obtain ⟨K,hK⟩ := exists_nat_gt (24 * (max 512 (4/d))^20)
  refine ⟨30000 / scaleFactor d ^ (11 / 20 : ℝ),by positivity,K,?_⟩
  intro k hk r lo hi L
  have dp : d ≤ 1-r := by linarith
  have p := hd.trans_le dp
  have le : max 512 (4/(1 - r)) ≤ max 512 (4/d) :=
    max_le_max le_rfl (div_le_div_of_nonneg_left (by norm_num) hd dp)
  have large : 24 * (max 512 (4/(1 - r)))^20 ≤ L := by
    have a := pow_le_pow_left₀ (by positivity) le 20
    unfold L
    linarith only [a, hK, show (K : ℝ) ≤ k by exact_mod_cast hk,lo]
  have g : scaleFactor d ≤ scaleFactor (1 - r) :=
    mul_le_mul_of_nonneg_left dp (by positivity)
  have lp : 0 ≤ L := by unfold L; positivity
  apply (explicit_upper k lo (by linarith) rfl large).trans
  have a := Real.rpow_le_rpow (div_nonneg lp (factor_pos p).le)
    (div_le_div_of_nonneg_left lp ap g) (by norm_num : (0 : ℝ) ≤ 11/20)
  rw [Real.div_rpow lp ap.le] at a
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left a (by norm_num)) _

end SquarePacking.WastedSpace.FourAngles

namespace SquarePacking.WastedSpace

/-- For fixed r the error is Oᵣ(L^(11 / 20)). The same upper bound holds
without a restriction on the orientations. -/
theorem four_orientation_upper {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K,
      let L := (k : ℝ) + r
      minimumWaste L ≤ orientationWaste 4 L ∧
      orientationWaste 4 L ≤
        10 / 3 * (12 * Real.sqrt 2 * (1 - r)) ^ (2 / 5 : ℝ) * L ^ (3 / 5 : ℝ) +
        C * L ^ (11 / 20 : ℝ) := by
  obtain ⟨C,hC,K,h⟩ := FourAngles.uniform_upper (sub_pos.mpr hu)
  refine ⟨C,hC,K,?_⟩
  intro k hk L
  exact ⟨minimumWaste_le_orientationWaste 4 (by unfold L; positivity),
    h k hk r hr (by linarith)⟩

end SquarePacking.WastedSpace
