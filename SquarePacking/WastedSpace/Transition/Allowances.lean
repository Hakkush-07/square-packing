module

public import SquarePacking.WastedSpace.Transition.JointEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform errors in the two directional comparisons -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste.Spans Real

/-- All choices precede the packing and the two wrapped fractions.
The resulting error is additive on a bounded total cost. -/
theorem allowances {M σ : ℝ} (hm : 1 ≤ M) (ps : 0 < σ) :
    ∃ ε β z a₀ : ℝ, 0 < ε ∧ ε ≤ σ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < z ∧ 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧
      ∀ a ∈ Icc (0 : ℝ) a₀,
      let t := 1 - a - tolerance (ε / β) / 4
      0 < t ∧ t ≤ 1 ∧ ∀ b ∈ Icc (0 : ℝ) (2 * M + ε),
        b / t + 2 * (2 * (ε / β) + 2 * β * z ^ 2 + 16 * √2 / z ^ 3) ≤ b + σ := by
  have pm := zero_lt_one.trans_le hm
  let z := max 1 (128 * √2 / σ)
  have lz : 1 ≤ z := le_max_left ..
  have pz := zero_lt_one.trans_le lz
  have v : 16 * √2 / z ^ 3 ≤ σ / 8 := by
    have h := (div_le_iff₀ ps).mp ((le_max_right ..).trans
      (pow_le_pow_right₀ lz (by decide : 1 ≤ 3) |>.trans' (le_of_eq (pow_one z).symm)))
    rw [div_le_iff₀ (by positivity : 0 < z ^ 3)]
    linarith
  let β := min 1 (σ / 16 / z ^ 2)
  have pb : 0 < β := by unfold β; positivity
  have ub : β ≤ 1 := min_le_left ..
  have small := (le_div_iff₀ (by positivity : 0 < z ^ 2)).mp
    (show β ≤ σ / 16 / z ^ 2 from min_le_right ..)
  let e := min (1 / 4) (min (σ / 16) (σ / 8 / (2 * M + 1)))
  have pe : 0 < e := by unfold e; positivity
  have le : e ≤ 1 / 4 := min_le_left ..
  have ee : e ≤ σ / 16 := (min_le_right ..).trans (min_le_left ..)
  have fee : e * (2 * M + 1) ≤ σ / 8 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..))
  have tpos := tolerance_pos pe
  have tol : tolerance e ≤ e := by
    have se : √e ≤ 1 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    have two : √2 ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have d : price e ≤ 1 := by
      unfold price distance
      nlinarith [mul_le_mul two se (sqrt_nonneg e) (by norm_num)]
    exact mul_le_of_le_one_left pe.le
      ((mul_le_of_le_one_right pe.le d).trans (by linarith))
  have he := mul_le_of_le_one_right pe.le ub
  refine ⟨e * β,β,z,e / 2,by positivity,by linarith,pb,ub,pz,by positivity,by linarith,?_⟩
  intro a ha
  rw [mul_div_cancel_right₀ _ pb.ne']
  let t := 1 - a - tolerance e / 4
  have low : 1 / 2 ≤ t := by unfold t; linarith [ha.2]
  have high : t ≤ 1 := by unfold t; linarith [ha.1]
  have pt : 0 < t := by linarith
  refine ⟨pt,high,?_⟩
  intro b hb
  have loss : b * (1 - t) ≤ σ / 8 := by
    rw [mul_comm]
    apply le_trans _ fee
    exact mul_le_mul (by unfold t; linarith [ha.2]) (by linarith [hb.2]) hb.1 pe.le
  have bound : b / t ≤ b + σ / 4 := by
    rw [div_le_iff₀ pt]
    linarith only [loss, mul_le_mul_of_nonneg_left low ps.le]
  linarith only [bound, ee, small, v]

end SquarePacking.WastedSpace.Transition
