module

public import SquarePacking.Deficiency.ShortSlope.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rescaling a fixed smooth weight

The support may be shorter than the nominal length U. This leaves
room for the movement of the right wall while keeping mass U m. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

/-- One constant controls the first and second orders for all scales
and all admissible working widths. -/
theorem rescale_lipschitz {w : ℝ → ℝ} {s : ℝ} (hw : ContDiff ℝ 2 w)
    (range : ∀ z, w z ∈ Icc 0 1) (supp : ∀ z ∉ Icc s (1 - s), w z = 0)
    (mass : 0 < ∫ z, w z) :
    ∃ C > (0 : ℝ), ∀ {U D : ℝ}, 0 < U → 10 ≤ s * U → (1 - s) * U ≤ D - 10 →
      Kernel (fun z => w (z / U)) D (U * ∫ z, w z) (C / U) (C / U ^ 2) ∧
      (∀ x y, |w (x / U) - w (y / U)| ≤ C / U * |x - y|) ∧
      (∀ x y, |deriv (fun z => w (z / U)) x - deriv (fun z => w (z / U)) y| ≤
        C / U ^ 2 * |x - y|) := by
  have compact : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := s) (b := 1 - s))
      (Function.support_subset_iff.mpr fun z nz =>
        Classical.byContradiction fun h => nz (supp z h))
  have cw : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have cd : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ (1 + 1) w from hw).deriv'
  obtain ⟨A, lip⟩ := cw.lipschitzWith_of_hasCompactSupport compact one_ne_zero
  obtain ⟨B, lip'⟩ := cd.lipschitzWith_of_hasCompactSupport compact.deriv one_ne_zero
  let C : ℝ := 1 + 3 * A + 4 * B
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C, pc, ?_⟩
  intro U D pu left right
  let v := fun z => w (z / U)
  have cv : ContDiff ℝ 1 v := cw.comp (contDiff_id.div_const U)
  have zero (z) (hz : z ∉ Icc 10 (D - 10)) : v z = 0 := by
    apply supp
    intro h
    exact hz ⟨left.trans ((le_div_iff₀ pu).mp h.1), ((div_le_iff₀ pu).mp h.2).trans right⟩
  have ext (z) (hz : z ∉ Icc 0 D) : v z = 0 :=
    zero z fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩
  have value : (∫ z in Icc 0 D, v z) = U * ∫ z, w z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero ext]
    unfold v
    rw [Measure.integral_comp_div, abs_of_pos pu, smul_eq_mul]
  have dx (z) : deriv v z = deriv w (z / U) / U := by
    have dh : HasDerivAt (fun x : ℝ => x / U) (1 / U) z := (hasDerivAt_id' z).div_const U
    exact ((cw.differentiable_one (z / U)).hasDerivAt.comp z dh).deriv.trans (by ring)
  refine ⟨?_, ?_, ?_⟩
  case refine_2 =>
    intro x y
    have h := lip.norm_sub_le (x / U) (y / U)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos pu] at h
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [A.coe_nonneg, B.coe_nonneg]) (by positivity))
  case refine_3 =>
    intro x y
    change |deriv v x - deriv v y| ≤ _
    have h := lip'.norm_sub_le (x / U) (y / U)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos pu] at h
    rw [dx, dx, ← sub_div, abs_div, abs_of_pos pu, div_mul_eq_mul_div, sq, ← div_div,
      mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [A.coe_nonneg, B.coe_nonneg]) (by positivity))) pu.le
  refine ⟨⟨⟨cv.continuous, fun _ _ => range _, mul_pos pu mass, value⟩,
    by positivity, zero, ?_⟩, cv, ?_, ?_⟩
  · intro x y near
    have h := lip.norm_sub_le (x / U) (y / U)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos pu] at h
    apply h.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left near A.coe_nonneg).trans
      (by unfold C; linarith [B.coe_nonneg])) pu.le
  · intro z
    change |deriv v z| ≤ _
    rw [dx, abs_div, abs_of_pos pu]
    apply div_le_div_of_nonneg_right _ pu.le
    have h := norm_deriv_le_of_lipschitz (x₀ := z / U) lip
    rw [Real.norm_eq_abs] at h
    exact h.trans (by unfold C; linarith [A.coe_nonneg, B.coe_nonneg])
  intro x y near
  change |deriv v x - deriv v y| ≤ _
  rw [dx, dx, ← sub_div, abs_div, abs_of_pos pu, sq, ← div_div]
  apply div_le_div_of_nonneg_right _ pu.le
  have h := lip'.norm_sub_le (x / U) (y / U)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos pu] at h
  apply h.trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left near B.coe_nonneg).trans
    (by unfold C; linarith [A.coe_nonneg])) pu.le

theorem rescale {w : ℝ → ℝ} {s : ℝ} (hw : ContDiff ℝ 2 w)
    (range : ∀ z, w z ∈ Icc 0 1) (supp : ∀ z ∉ Icc s (1 - s), w z = 0)
    (mass : 0 < ∫ z, w z) :
    ∃ C > (0 : ℝ), ∀ {U D : ℝ}, 0 < U → 10 ≤ s * U → (1 - s) * U ≤ D - 10 →
      Kernel (fun z => w (z / U)) D (U * ∫ z, w z) (C / U) (C / U ^ 2) := by
  obtain ⟨C, pc, scale⟩ := rescale_lipschitz hw range supp mass
  exact ⟨C, pc, fun pu left right => (scale pu left right).1⟩

end SquarePacking.Deficiency.ShortSlope
