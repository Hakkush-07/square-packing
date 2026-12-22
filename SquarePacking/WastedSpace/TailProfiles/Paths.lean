module

public import SquarePacking.WastedSpace.TailProfiles.Variation
public import SquarePacking.WastedSpace.TailProfiles.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stopping flow lines using the variation of the phase rate -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

variable {n : ℕ} {a s : ℝ}

private theorem path_derivative (d : TransportDirection) {g : Point → ℝ} (hg : ContDiff ℝ 1 g)
    (z : Point) {v : ℝ} (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (g ∘ d.physical) z (v, 1)‖ₑ ≤ ENNReal.ofReal 2 *
      ENNReal.ofReal ‖physicalGradient g (d.physical z)‖ := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [((hg.differentiable_one (d.physical z)).hasFDerivAt.comp z
    d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv]
  let J := fderiv ℝ g (d.physical z)
  let N := ‖physicalGradient g (d.physical z)‖
  have a : ‖J (d.physical (1, 0))‖ ≤ N := by
    rw [Real.norm_eq_abs]
    cases d
    · exact Complex.abs_re_le_norm (physicalGradient g z)
    · exact Complex.abs_im_le_norm (physicalGradient g z.swap)
  have b : ‖J (d.physical (0, 1))‖ ≤ N := by
    rw [Real.norm_eq_abs]
    cases d
    · exact Complex.abs_im_le_norm (physicalGradient g z)
    · exact Complex.abs_re_le_norm (physicalGradient g z.swap)
  change ‖J (d.physical (v, 1))‖ ≤ 2 * N
  rw [show ((v, 1) : Point) = v • ((1, 0) : Point) + (0, 1) by ext <;> simp,
    map_add, map_smul, map_add, map_smul, two_mul]
  apply (norm_add_le ..).trans
  rw [norm_smul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hv).trans a) b

private theorem rate_lower {x y : ℝ} (sp : 0 < s) (sm : 2 * s ≤ 1)
    (yp : 0 ≤ y) (ys : y ≤ s) (yx : y ≤ x) :
    y ^ 2 / 4 ≤ 2 * ((Real.cos (smoothSaturation s x))⁻¹ - 1) := by
  let u := smoothSaturation s x
  have yu : y ≤ u := by
    have mono : Monotone (smoothSaturation s) := monotone_of_deriv_nonneg
      (fun t => (hasDerivAt_smoothSaturation s t).differentiableAt)
      (fun t => by rw [(hasDerivAt_smoothSaturation s t).deriv]; exact saturationBump.nonneg)
    exact (smoothSaturation_eq_self sp (by rwa [abs_of_nonneg yp] : |y| ≤ s)).symm.le.trans
      (mono yx)
  have small : |u| ≤ 1 := (abs_smoothSaturation_le sp x).trans sm
  have cp := Real.cos_pos_of_mem_Ioo (abs_lt.mp (small.trans_lt (by linarith [Real.pi_gt_three])))
  have le := Real.cos_le_one_sub_mul_cos_sq (small.trans (by linarith [Real.pi_gt_three]))
  have low : 1 / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < Real.pi ^ 2)]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have inv : 1 - Real.cos u ≤ (Real.cos u)⁻¹ - 1 := by
    rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ cp]
    nlinarith [sq_nonneg (1 - Real.cos u)]
  change _ ≤ 2 * ((Real.cos u)⁻¹ - 1)
  linarith only [inv, le, mul_le_mul_of_nonneg_right low (sq_nonneg u),
    pow_le_pow_left₀ yp yu 2]

/-- Excluding paths with large secant variation makes the band cost exactly
the gap indicator along all surviving trajectories. -/
theorem path_filter :
    ∃ b > (0 : ℝ), ∀ {a : ℝ} {n : ℕ} (P : Packing (Fin n) a a), 0 ≤ a →
    ∀ {s : ℝ}, 0 < s → 2 * s ≤ 1 →
    let tile := P.pinwheelCompletion
    ∀ {K τ t₀ : ℝ} {d : TransportDirection}
      {F : TransverseFlow (d.velocity tile (K * τ)) t₀}, CostControlledFlow d tile K τ F →
      0 ≤ K → 0 < K * τ → 2 * (K * τ) ≤ 1 / 2 →
    ∃ U : Set ℝ, MeasurableSet U ∧
      (∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' (F.label ⁻¹' U)ᶜ) ≤ ENNReal.ofReal
        (variation P s / (b * s ^ 2) + K * ((diskArea 10).toReal * P.waste))) ∧
      ∀ l ∈ F.survivingLabels d tile τ, l ∈ U → ∀ y,
        let p := d.physical (F.sectionPath l y)
        P.bandCost s (K * τ) p = gapIndicator tile p := by
  obtain ⟨C, _, hC, _, lower⟩ := exists_averagedInclination_bounds.{0}
  let c := min 1 C
  have cp : 0 < c := lt_min zero_lt_one hC
  let b := c ^ 2 / 32
  have bp : 0 < b := by unfold b; positivity
  refine ⟨b, bp, ?_⟩
  intro a n P ha s sp sm tile K τ t₀ d F H kp hr cap
  have hd := P.pinwheelCompletion_disjoint ha ha
  let q := transportSecant tile s
  let W := fun z => ENNReal.ofReal ‖physicalGradient q (d.physical z)‖
  let T := b * s ^ 2
  have tp : 0 < T := by unfold T; positivity
  have cq : ContDiff ℝ 1 q := (contDiff_transportSecant tile hd sp
    (by linarith [Real.pi_gt_three])).of_le (by simp)
  have mw : Measurable W := (((continuous_physicalGradient cq).norm).comp
    d.physical.continuous).measurable.ennreal_ofReal
  have cv : ContDiff ℝ 1 (d.velocity tile (K * τ)) :=
    (d.contDiff_velocity tile hd _).of_le (by simp)
  have mU := F.measurableSet_lowCostLabels cv mw T
  refine ⟨_, mU, ?_, ?_⟩
  · intro y
    rw [preimage_compl, F.preimage_labels_section, ← image_compl_eq (F.bijective y)]
    have bound := F.volume_compl_lowCostLabels_le cv mw tp
    have mass : (∫⁻ p, W p) = ENNReal.ofReal (variation P s) := by
      rw [show (∫⁻ p, W p) = _ from d.lintegral_physical
        (fun p => ENNReal.ofReal ‖physicalGradient q p‖),
        ← ofReal_integral_eq_lintegral_ofReal (secant_integrable P ha sp sm)
          (ae_of_all _ fun p => norm_nonneg _)]
      rfl
    rw [mass] at bound
    have hp := variation_nonneg P s
    have ep := P.waste_nonneg ha ha
    apply (section_image_le_measure_add_jacobian_error mU.compl
      (fun l _ => (F.hasDerivAt_position cv y l).hasDerivWithinAt)).trans
    apply (add_le_add bound (H.jacobian_budget y)).trans_eq
    rw [P.volume_pinwheelCompletion_uncovered ha,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos tp,
      ENNReal.ofReal_mul kp, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (diskArea_ne_top _)]
  intro l hl hu y p
  let z := F.sectionPath l
  have obs := F.observable_variation_le (cq.comp d.physical.toContinuousLinearEquiv.contDiff)
    cv.continuous y l
  have zero : q (d.physical (l, t₀)) = 0 := by
    simp [q, transportSecant, H.exterior_inclination t₀ le_rfl l]
  change ENNReal.ofReal |q p - q (d.physical (l, t₀))| ≤ _ at obs
  rw [zero, sub_zero] at obs
  have along (t : ℝ) := path_derivative d cq (z t)
    ((d.norm_velocity_le tile hr (z t)).trans (by linarith))
  have cost : F.weightedCost W l ≤ ENNReal.ofReal T := le_of_lt hu
  have angle : ENNReal.ofReal |q p| ≤ ENNReal.ofReal (4 * T) := calc
    _ ≤ ∫⁻ t, ENNReal.ofReal 2 * W (z t) := obs.trans (lintegral_mono along)
    _ = ENNReal.ofReal 2 * ∫⁻ t, W (z t) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 * (2 * ENNReal.ofReal T) := mul_le_mul_right
      ((F.trajectory_cost_le_two W (fun t => (H.jacobian_bounds t l hl.1).1)).trans
        (mul_le_mul_right cost 2)) _
    _ = ENNReal.ofReal (4 * T) := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ← mul_assoc]; norm_num
  have ub := (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp angle)
  have hz : P.weightDensity (P.bandWeight s (K * τ)) p = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : p ∈ (P.tile i).openTile
    · rw [indicator_of_mem hi]
      have low := (lower _ tile hd (.inl i) p ((P.tile i).openTile_subset_closedTile hi)).1
      unfold Packing.bandWeight
      split
      · next h =>
        have xy : c * s ≤ averagedInclination tile p :=
          (mul_le_mul (min_le_right ..) h.1.le sp.le hC.le).trans low
        have lb := rate_lower sp sm (by positivity)
          (mul_le_of_le_one_left sp.le (show c ≤ 1 from min_le_left ..)) xy
        change (c * s) ^ 2 / 4 ≤ q p at lb
        unfold T b at ub
        linarith only [lb, ub, show 0 < c ^ 2 * s ^ 2 by positivity]
      · rfl
    · exact indicator_of_notMem hi _
  simp only [Packing.bandCost, hz, ENNReal.ofReal_zero, add_zero]
  rfl

end SquarePacking.WastedSpace.TailProfiles
