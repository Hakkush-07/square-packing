module

public import SquarePacking.WastedSpace.TwoOrientationBelow.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The smoothed angular cutoff on the original square
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TwoOrientationBelow

open Fourier

variable {L : ℝ} {n : ℕ}

private theorem incoming (P : Packing (Fin n) L L) (hl : 0 ≤ L) (b : ℝ) :
    ∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c →
      (angularCutoff P.pinwheelCompletion b p : ℂ) = 1 := by
  let g := averagedInclination P.pinwheelCompletion
  have hg := (hasCompactSupport_orientationFields _ (P.pinwheelCompletion_disjoint hl hl)
    (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted).1
  obtain ⟨x,hx⟩ := (hg.isCompact.image continuous_fst).bddBelow
  obtain ⟨y,hy⟩ := (hg.isCompact.image continuous_snd).bddBelow
  refine ⟨min x y - 1,?_⟩
  intro p hp
  have z : g p = 0 := by
    by_contra h
    have hm : p ∈ tsupport g := subset_tsupport _ h
    have mx : x ≤ p.1 := hx ⟨p,hm,rfl⟩
    have my : y ≤ p.2 := hy ⟨p,hm,rfl⟩
    rcases hp with h | h <;> linarith [min_le_left x y,min_le_right x y]
  change (saturationBump (g p / b) : ℂ) = 1
  rw [z,zero_div,saturationBump.one_of_mem_closedBall (by change dist (0:ℝ) 0 ≤ 1; simp)]
  simp

private theorem gradient {f : Point → ℝ} (sf : ContDiff ℝ 1 f)
    (hi : Integrable (fun p => ‖physicalGradient f p‖))
    {A : ℝ} (hv : (∫ p, ‖physicalGradient f p‖) ≤ A) (v : Point) (h : Axis v) :
    (∫⁻ p, ‖directional v (fun q => (f q : ℂ)) p‖ₑ) ≤ ENNReal.ofReal A := by
  apply le_trans _ (ENNReal.ofReal_le_ofReal hv)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
  refine lintegral_mono fun p => ?_
  have eq : directional v (fun q => (f q : ℂ)) p = (fderiv ℝ f p v : ℂ) :=
    congrArg (fun D : Point →L[ℝ] ℂ => D v)
      ((Complex.ofRealCLM.hasFDerivAt.comp p (sf.differentiable_one p).hasFDerivAt).fderiv)
  rw [eq, ← ofReal_norm, Complex.norm_real,Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  rcases h with rfl | rfl
  · exact Complex.abs_re_le_norm (physicalGradient f p)
  · exact Complex.abs_im_le_norm (physicalGradient f p)

/-- With cutoff b/2 and smoothing radius 1/b, the three costs are O(E).
The approximation error carries a factor b² from the two sinc means. -/
theorem mask_bounds :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {b : ℝ},
      1 ≤ L → 1 ≤ P.waste → 0 < b → b ≤ 1 → (∀ i, (P.tile i).inclination ≤ b) →
      ∃ ψ : Point → ℂ, ContDiff ℝ 2 ψ ∧
        ENNReal.ofReal (b ^ 2) *
          (∫⁻ p, ‖ψ p - (tileCutoff P.pinwheelCompletion (b/2) p : ℂ)‖ₑ) ≤
            ENNReal.ofReal (C * P.waste) ∧
        (∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p)) ≤ ENNReal.ofReal (C * P.waste) ∧
        ‖∑ i, ∫ p in (P.tile i).openTile, ψ p * planeMode 1 1 p‖ₑ ≤
          ENNReal.ofReal (C * P.waste) := by
  obtain ⟨U,hU,comp⟩ := exists_cutoff_discrepancy.{0}
  obtain ⟨V,hV,variation⟩ := exists_angularCutoff_variation.{0}
  obtain ⟨K,hK,S,hS,sm⟩ := smooth_bounds
  obtain ⟨G,hG,bg⟩ := exists_real_packing_background_bound.{0}
  let C := 2*U + 4*V + 18*K*V + G*(1+S)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro L n P b hl big hb h1 cap
  have lp := zero_le_one.trans hl
  have he := zero_le_one.trans big
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint lp lp
  have hw := P.volume_pinwheelCompletion_uncovered lp
  let f := angularCutoff tile (b/2)
  let u := fun p => (f p : ℂ)
  have sf : ContDiff ℝ 1 f := (saturationBump.contDiff.comp
    ((contDiff_averagedInclination tile hd).div_const (b/2))).of_le (by simp)
  have su : ContDiff ℝ 1 u := Complex.ofRealCLM.contDiff.comp sf
  have bd (p) : ‖u p‖ ≤ 1 := by
    rw [show u p = (f p : ℂ) from rfl, Complex.norm_real,Real.norm_eq_abs]
    exact (abs_of_nonneg saturationBump.nonneg).le.trans saturationBump.le_one
  obtain ⟨hi,hv⟩ := variation _ tile hd (hw.trans_ne ENNReal.ofReal_ne_top) (half_pos hb)
  rw [hw, ENNReal.toReal_ofReal he] at hv
  let A := V / (b/2) * P.waste
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have grad := gradient sf hi hv
  let ψ := smooth u (1/b)
  obtain ⟨cs,unit,dx,mixed,cost⟩ := sm hb h1 ha su bd grad
  have eq : K * b * A = 2*K*V*P.waste := by unfold A; field_simp
  have less : 2*K*V ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ K*V by positivity,show 0 ≤ G*(1+S) by positivity]
  refine ⟨ψ,cs,?_,cost.trans (ENNReal.ofReal_le_ofReal
    (eq.trans_le (mul_le_mul_of_nonneg_right less he))),?_⟩
  · have approx := smooth_approx su bd (show 0 < 1/b by positivity) ha
      (grad _ (Or.inl rfl)) (grad _ (Or.inr rfl))
    have cmp := comp _ tile hd (half_pos hb) (by linarith)
    rw [hw] at cmp
    have pt (p) : ‖ψ p - (tileCutoff tile (b/2) p : ℂ)‖ₑ ≤ ‖ψ p - u p‖ₑ +
        ENNReal.ofReal |tileCutoff tile (b/2) p - f p| := by
      rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      apply (norm_sub_le_norm_sub_add_norm_sub _ (u p) _).trans_eq
      simp [u,← Complex.ofReal_sub,abs_sub_comm,add_comm]
    apply le_trans (mul_le_mul_right (lintegral_mono pt) _)
    rw [lintegral_add_left (f := fun p => ‖ψ p - u p‖ₑ)
      (cs.continuous.sub su.continuous).measurable.eNorm]
    apply (mul_le_mul_right (add_le_add approx cmp) _).trans
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ U/(b/2)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (sq_nonneg b)]
    apply ENNReal.ofReal_le_ofReal
    have e : b^2 * (2*(1/b)*A + U/(b/2)*P.waste) = (4*V + 2*b*U)*P.waste := by
      unfold A; field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ he
    dsimp [C]
    linarith [mul_le_of_le_one_left hU.le h1,show 0 ≤ K*V by positivity,
      show 0 ≤ G*(1+S) by positivity]
  · obtain ⟨c,hc⟩ := incoming P lp (b/2)
    have inc := smooth_incoming su.continuous (show 0 < 1/b by positivity) hc
    have all (i) : saturationBump (P.tile i).inclination = 1 := by
      apply saturationBump.one_of_mem_closedBall
      change dist _ 0 ≤ 1
      rw [Real.dist_0_eq_abs,abs_of_nonneg (P.tile i).inclination_nonneg]
      exact (cap i).trans h1
    have z := bg _ P hl hl big (m := 1) (n := 1) one_ne_zero one_ne_zero
      one_pos le_rfl hS cs unit dx ⟨_,inc⟩
    simp only [all,one_smul,Int.cast_one,abs_one,one_mul,div_one,mul_assoc] at z
    simp only [planeMode,Int.cast_one]
    apply z.trans
    apply (add_le_add le_rfl (mul_le_mul_right mixed _)).trans
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [eq]
    dsimp [C]
    linarith only [mul_nonneg hU.le he,mul_nonneg hV.le he,show 0 ≤ K*V*P.waste by positivity]

end SquarePacking.WastedSpace.TwoOrientationBelow
