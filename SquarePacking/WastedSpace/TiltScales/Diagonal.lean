module

public import SquarePacking.WastedSpace.TiltScales.WeightedTest
public import SquarePacking.WastedSpace.TiltScales.SignedCutoff
public import SquarePacking.WastedSpace.OrientationThreshold.Moment
public import SquarePacking.WastedSpace.GridThreshold.FourierCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The localized diagonal test above a grid

The smooth field targets the cutoff with multiplier K. The comparison
against the board uses multiplier 2K, hence retains every target unchanged.
Its term in Y/(2Kr) has an absolute constant, independent of K.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TiltScales

open Fourier TwoOrientationBelow OrientationThreshold

private theorem nested_cutoffs {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (q : UnitSquare) (h : gridCutoff K r q ≠ 0) : gridCutoff (2*K) r q = 1 := by
  have cap := le_of_not_gt (mt (gridCutoff_zero hK hr q) h)
  have le : AboveInt.slitInclination r q ≤ 2*K*r := by
    apply max_le (by positivity)
    linarith only [cap]
  simp [gridCutoff,max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr le) (by positivity : 0 ≤ 2*K*r))]

private theorem sum_lower {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    exceptionalEnergy P w ≤ 625 * ‖∑ i, w i • diagonal (P.tile i)‖ := by
  classical
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
  rw [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (diagonal_positive (P.tile i)) (hw i)
  rw [Complex.smul_re,smul_eq_mul,mul_left_comm]
  simpa only [mul_ite,mul_zero] using h

private theorem mixed_cost {ψ : Point → ℂ} (cs : ContDiff ℝ 2 ψ) {R : ℝ} (hr : 0 ≤ R)
    (cost : (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) ≤ ENNReal.ofReal R) :
    let f := fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖
    Integrable f ∧ (∫ p, f p) ≤ R := by
  intro f
  have dx : ContDiff ℝ 1 (directional (1, 0) ψ) :=
    (cs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have cont : Continuous (directional (0, 1) (directional (1, 0) ψ)) :=
    (dx.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have int : Integrable (directional (0, 1) (directional (1, 0) ψ)) :=
    ⟨cont.aestronglyMeasurable,cost.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨int.norm,(ENNReal.ofReal_le_ofReal_iff hr).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal int.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simpa only [ofReal_norm] using cost

/-- The first three terms are the cost of cellwise cancellation.
The cubic tile remainder costs b times the full energy. In the last
term only the retained energy appears. -/
theorem localized_diagonal :
    ∃ D > (0 : ℝ), ∃ C > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {k n : ℕ} {K r : ℝ}, 1 ≤ k → AboveInt.slitThresholdConst ≤ K →
      0 < r → r ≤ η → (4*K + AboveInt.slitThresholdConst)*r ≤ 1 / 16 →
      ∀ P : Packing (Fin n) (k+r) (k+r),
      let b := (4*K + AboveInt.slitThresholdConst)*r
      let w := fun i => gridCutoff K r (P.tile i)
      let Y := AboveInt.nonSlitWaste P r
      let T := P.waste + Y / Real.sqrt r
      let M := cutoffEnergy P w + (P.waste + Y/r)
      exceptionalEnergy P w ≤ 625 * (1 + 2*P.waste + D/(2*K*r)*Y +
        162*b*P.angularEnergy + C*(b+b^2*T)*M) := by
  obtain ⟨U,hU,η₀,h₀,test⟩ := localized_test
  obtain ⟨D,η₁,hD,h₁,board⟩ := exists_gridCutoff_diagonal_sum
  obtain ⟨J,hJ,S,hS,sm⟩ := smooth_bounds
  let V := (4+J)*U
  have hv : 0 < V := by unfold V; positivity
  refine ⟨D,hD,26*V,by positivity,min η₀ η₁,lt_min h₀ h₁,?_⟩
  intro k n K r hk hK hr tiny cap P b w Y T M
  have hsl : 1 ≤ AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  have large := hsl.trans hK
  have kp := zero_lt_one.trans_le large
  have rb : r ≤ b := le_mul_of_one_le_left hr.le (by linarith)
  have hb := hr.trans_le rb
  have one : b ≤ 1 := cap.trans (by norm_num)
  have hl : 0 ≤ (k:ℝ) + r := by positivity
  have hE := P.waste_nonneg hl hl
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := by unfold T; positivity
  have nn (i) : 0 ≤ w i := (gridCutoff_mem ..).1
  have hX : 0 ≤ cutoffEnergy P w :=
    Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (sq_nonneg _)
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨u,e,su,bd,⟨c,inc⟩,grad,ne,err,dev⟩ := test hl large hr
    (tiny.trans (min_le_left ..)) rb cap P
  let A := U*(1+b*T)*M
  let R := V*(b+b^2*T)*M
  have ha : 0 ≤ A := by unfold A; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  let ψ := smooth u (1/b)
  obtain ⟨cs,unit,dx,mixed,cost⟩ := sm hb one ha su bd grad
  have jr : J*b*A ≤ R := by
    unfold R A V
    linarith only [show 0 ≤ U*b*M by positivity,show 0 ≤ U*b^2*T*M by positivity]
  let d := fun p => ‖ψ p - u p‖ₑ + ENNReal.ofReal (e p)
  have loss : ENNReal.ofReal (b^2) * (∫⁻ p, d p) ≤ ENNReal.ofReal R := by
    have approx := smooth_approx su bd (show 0 < 1/b by positivity) ha
      (grad _ (Or.inl rfl)) (grad _ (Or.inr rfl))
    unfold d
    rw [lintegral_add_left (f := fun p => ‖ψ p - u p‖ₑ)
      (cs.continuous.sub su.continuous).measurable.eNorm]
    apply (mul_le_mul_right (add_le_add approx err) _).trans
    change ENNReal.ofReal (b^2) * (ENNReal.ofReal (2*(1/b)*A) +
      ENNReal.ofReal (U*(1+T)*M)) ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (sq_nonneg b)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add,show b^2 * (2*(1/b)*A) = 2*b*A by field_simp]
    unfold R V A
    linarith only [mul_le_mul_of_nonneg_right (show b^2 ≤ b by nlinarith)
      (mul_nonneg hU.le hm),show 0 ≤ U*b*M by positivity,show 0 ≤ U*b^2*T*M by positivity,
      show 0 ≤ J*U*(b+b^2*T)*M by positivity]
  let v := fun i => gridCutoff (2*K) r (P.tile i)
  let H := 1 + 2*P.waste + D/(2*K*r)*Y + 24*R
  have hH : 0 ≤ H := by unfold H; positivity
  have bg : ‖∑ i, v i • ∫ p in (P.tile i).openTile, ψ p * planeMode 1 1 p‖ₑ ≤
      ENNReal.ofReal H := by
    obtain ⟨im,mb⟩ := mixed_cost cs hR (mixed.trans (ENNReal.ofReal_le_ofReal jr))
    have sum := board (show AboveInt.slitThresholdConst ≤ 2*K by linarith)
      hr (tiny.trans (min_le_right ..)) hk P cs unit ⟨S,hS,dx⟩
      ⟨_,0,smooth_incoming su.continuous (show 0 < 1/b by positivity) inc⟩ im
    simp_rw [setIntegral_congr_set (UnitSquare.closedTile_ae_eq_openTile _)] at sum
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left mb (by norm_num)))
  have upper (i) (hi : v i ≠ 0) : (P.tile i).inclination ≤ b := by
    have h := le_of_not_gt (mt (gridCutoff_zero (show 0 < 2*K by positivity) hr _) hi)
    unfold b
    linarith only [h]
  apply (sum_lower P nn).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (weighted_diagonal_sum P hb (cap.trans (by norm_num)) hR hH w v
    (fun _ => gridCutoff_mem ..) (fun i => nested_cutoffs kp hr _) upper cs unit (d := d)
    ?_ loss (cost.trans (ENNReal.ofReal_le_ofReal jr)) bg).trans
  · unfold H R
    exact le_of_eq (by ring)
  · intro i hi p mem
    dsimp only [d]
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (ne _),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (norm_nonneg _) (ne _))]
    apply ENNReal.ofReal_le_ofReal
    exact (norm_sub_le_norm_sub_add_norm_sub _ (u p) _).trans
      (by linarith only [dev i hi p mem])

end SquarePacking.WastedSpace.TiltScales
