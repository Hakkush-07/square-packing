module

public import SquarePacking.WastedSpace.OrientationThreshold.Localization
public import SquarePacking.WastedSpace.TwoOrientationBelow.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing the localized test at the reciprocal tilt scale
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open Fourier TwoOrientationBelow

def budget (E A b : ℝ) : ℝ := E + b*A + b^2*E*(E+A)

theorem smoothed :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ {n : ℕ} {a b : ℝ} (P : Packing (Fin n) a a),
      1 ≤ a → 1 ≤ P.waste → 0 < b → b ≤ δ → (∀ i, (P.tile i).inclination ≤ b) →
      let R := budget P.waste P.angularEnergy b
      ∃ (ψ : Point → ℂ) (d : Point → ℝ≥0∞), ContDiff ℝ 2 ψ ∧ (∀ p, ‖ψ p‖ ≤ 1) ∧
        (∀ i p, p ∈ (P.tile i).openTile →
          ‖ψ p - target (P.tile i)‖ₑ ≤ ENNReal.ofReal (32*b) + d p) ∧
        ENNReal.ofReal (b^2) * (∫⁻ p, d p) ≤ ENNReal.ofReal (C * R) ∧
        (∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p)) ≤ ENNReal.ofReal (C * R) ∧
        ‖∑ i, ∫ p in (P.tile i).openTile, ψ p * planeMode 1 1 p‖ₑ ≤
          ENNReal.ofReal (C * R) := by
  obtain ⟨U,hU,η,hη,loc⟩ := localized
  obtain ⟨K,hK,S,hS,sm⟩ := smooth_bounds
  obtain ⟨G,hG,bg⟩ := exists_real_packing_background_bound.{0}
  let C := 3*U + 8*K*U + G*(1+S)
  refine ⟨C,by dsimp [C]; positivity,min η 1,lt_min hη one_pos,?_⟩
  intro n a b P hl big hb h1 cap R
  obtain ⟨hη',one⟩ := le_min_iff.mp h1
  have lp := zero_le_one.trans hl
  have he := zero_le_one.trans big
  have a0 : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ R := by unfold R budget; positivity
  obtain ⟨u,e,su,bd,⟨c,hc⟩,grad,ne,err,dev⟩ := loc P lp hb hη' cap
  let A := U*(P.angularEnergy+b*P.waste*(P.waste+P.angularEnergy))
  have ha : 0 ≤ A := by unfold A; positivity
  let ψ := smooth u (1/b)
  obtain ⟨cs,unit,dx,mixed,cost⟩ := sm hb one ha su bd grad
  have eq : b*A ≤ U*R := by
    unfold R budget A
    linarith only [mul_nonneg hU.le he]
  let d (p) := ‖ψ p - u p‖ₑ + ENNReal.ofReal (e p)
  have pos : 0 ≤ K*U := by positivity
  have pg : 0 ≤ G*(1+S) := by positivity
  have km : K*b*A ≤ K*U*R := by
    linarith only [mul_le_mul_of_nonneg_left eq hK.le]
  refine ⟨ψ,d,cs,unit,?_,?_,cost.trans (ENNReal.ofReal_le_ofReal
    (km.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith) hr))),?_⟩
  · intro i p m
    dsimp only [d]
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (ne _),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (norm_nonneg _) (ne _))]
    exact ENNReal.ofReal_le_ofReal (by
      linarith only [norm_sub_le_norm_sub_add_norm_sub (ψ p) (u p) (target (P.tile i)),dev i p m])
  · have approx := smooth_approx su bd (show 0 < 1/b by positivity) ha
      (grad _ (Or.inl rfl)) (grad _ (Or.inr rfl))
    unfold d
    rw [lintegral_add_left (f := fun p => ‖ψ p - u p‖ₑ)
      (cs.continuous.sub su.continuous).measurable.eNorm]
    apply (mul_le_mul_right (add_le_add approx err) _).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (sq_nonneg b)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 3*U ≤ C by dsimp [C]; linarith) hr)
    rw [mul_add,show b^2 * (2*(1/b)*A) = 2*b*A by field_simp]
    unfold R budget A
    linarith only [mul_nonneg hU.le he,show 0 ≤ U*b*P.angularEnergy by positivity]
  · have inc := smooth_incoming su.continuous (show 0 < 1/b by positivity) hc
    have all (i) : saturationBump (P.tile i).inclination = 1 := by
      apply saturationBump.one_of_mem_closedBall
      change dist _ 0 ≤ 1
      rw [Real.dist_0_eq_abs,abs_of_nonneg (P.tile i).inclination_nonneg]
      exact (cap i).trans one
    have z := bg _ P hl hl big (m := 1) (n := 1) one_ne_zero one_ne_zero
      one_pos le_rfl hS cs unit dx (w := 0) ⟨_,inc⟩
    simp only [all,one_smul,Int.cast_one,abs_one,one_mul,div_one,mul_assoc] at z
    simp only [planeMode,Int.cast_one]
    apply z.trans
    apply (add_le_add le_rfl (mul_le_mul_right mixed _)).trans
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have small : P.waste ≤ R := by
      unfold R budget
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    unfold C
    linarith only [mul_le_mul_of_nonneg_left small pg,km,mul_nonneg hU.le hr]

end SquarePacking.WastedSpace.OrientationThreshold
