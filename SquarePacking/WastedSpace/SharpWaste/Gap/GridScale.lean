module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed overlap and vanishing relative margins at the packing scales -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

open Filter

/-- Once the spacing denominator d is fixed, a column has width of
order x^18, while the extra height at each end is of order x^12.
The number of skipped observations does not enter the overlap. -/
theorem grid_scale {V T d radius J err : ℝ} (nv : 0 ≤ V) (nt : 0 ≤ T)
    (fine : 1 ≤ d) (pr : 1 ≤ radius) (pe : 0 < err) :
    ∃ k : ℕ, ∀ᶠ x : ℝ in atTop, ∃ W H : ℝ,
      Size (x ^ 30) (V / x ^ 6) H W (radius * x ^ 12) (x ^ 11) (1 / x ^ 2)
        (x ^ 12 / d) (T * x ^ 24) k ∧
      ∀ (span : ℝ) (n : ℕ), span ≤ T * x ^ 24 → (n : ℝ) ≤ J * x ^ 12 →
        2 * (V / x ^ 6 * (span + 2 * (V / x ^ 6 * x ^ 30) + n * (4 * H))) ≤ err * x ^ 24 := by
  let E := 4 * (V * (T + 2 * V + 2)) + 3
  let B := 2 * V * E + 1
  have ep : 0 < E := by unfold E; positivity
  have bn : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have pd := zero_lt_one.trans_le fine
  obtain ⟨k,hk⟩ := exists_nat_gt (8 * B * d)
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (16 * d),eventually_ge_atTop (2 * E),
    eventually_ge_atTop B,eventually_ge_atTop (2 * (V * (T + 2 * V + J * (4 * B))) / err)]
      with x wide long tall small
  have hx : 2 ≤ x := by linarith
  have one : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le one
  have cap (n : ℕ) (pos : n ≠ 0) := le_self_pow₀ one pos
  have sq : (1 / x ^ 2) ^ 2 ≤ 1 / 16 := by
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (16 : ℝ) = (2 : ℝ) ^ (2 * 2) by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) hx _))
  have ex : 16 * x ^ 11 ≤ x ^ 12 / d := by
    apply (le_div_iff₀ pd).mpr
    linarith only [mul_le_mul_of_nonneg_right wide (pow_nonneg px.le 11)]
  have eq : V / x ^ 6 * x ^ 30 = V * x ^ 24 := by field_simp
  refine ⟨E * x ^ 18,B * x ^ 12,⟨by positivity,?_,by positivity,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (long.trans (cap 12 (by decide)))
      (pow_nonneg px.le 18)]
  · exact one_le_mul_of_one_le_of_one_le bn (one_le_pow₀ one)
  · rw [show V / x ^ 6 * (2 * (E * x ^ 18)) = 2 * V * E * x ^ 12 by field_simp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · linarith only [ex,show 1 ≤ x ^ 11 from one_le_pow₀ one]
  · rw [show (k : ℝ) * (x ^ 12 / d / 4) = (k * x ^ 12) / (4 * d) by ring]
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right hk (pow_pos px 12)]
  · exact (div_le_self (by positivity) fine).trans (le_mul_of_one_le_left (by positivity) pr)
  · linarith only [ex,pow_pos px 11,mul_le_mul_of_nonneg_right sq
      (show 0 ≤ x ^ 12 / d + 2 * x ^ 11 by positivity)]
  · rw [eq]
    have pad : B * x ^ 12 ≤ x ^ 24 := by
      linarith only [mul_le_mul_of_nonneg_right (tall.trans (cap 12 (by decide)))
        (pow_nonneg px.le 12)]
    have est : T * x ^ 24 + 2 * (V * x ^ 24) + 2 * (B * x ^ 12) ≤
        (T + 2 * V + 2) * x ^ 24 := by linarith only [pad]
    have le := mul_le_mul_of_nonneg_left est (show 0 ≤ V / x ^ 6 by positivity)
    rw [show V / x ^ 6 * ((T + 2 * V + 2) * x ^ 24) =
      V * (T + 2 * V + 2) * x ^ 18 by field_simp] at le
    unfold E
    linarith only [le,show 1 ≤ x ^ 18 from one_le_pow₀ one]
  intro span n low count
  rw [eq]
  have tot : span + 2 * (V * x ^ 24) + n * (4 * (B * x ^ 12)) ≤
      (T + 2 * V + J * (4 * B)) * x ^ 24 := by
    linarith only [low,mul_le_mul_of_nonneg_right count
      (show 0 ≤ 4 * (B * x ^ 12) by positivity)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tot
    (show 0 ≤ V / x ^ 6 by positivity)) (show (0 : ℝ) ≤ 2 by norm_num)).trans
  rw [show 2 * (V / x ^ 6 * ((T + 2 * V + J * (4 * B)) * x ^ 24)) =
    2 * (V * (T + 2 * V + J * (4 * B))) * x ^ 18 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).mp
    (small.trans (cap 6 (by decide)))) (pow_nonneg px.le 18)]

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
