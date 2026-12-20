module

public import SquarePacking.WastedSpace.GridThreshold.Cells
public import SquarePacking.Transport.TransportFields
import SquarePacking.Geometry.OrientationGradient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A phase speed controlled by the uncovered area outside the slits

Average the capped tile speed `sec(min(α, τ)) - 1` directly. Below the slit
threshold its slope is of order `ε`. Above that threshold its variation is
controlled by the truncated inclination. Missing mass in the averaging
kernel costs at most `τ²` times the local waste, which is `ε` times that
waste for the transport scale `τ = √ε`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

/-- The excess secant speed, held constant at inclinations above the transport cutoff. -/
def cappedSecant (τ x : ℝ) := 1 / Real.cos (min x τ) - 1

private theorem secant_lipschitz {x y r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ r)
    (hr : r ≤ 1 / 2) : |1 / Real.cos x - 1 / Real.cos y| ≤ 4 * r * (y - x) := by
  have cmin (z : ℝ) (h₀ : 0 ≤ z) (hz : z ≤ r) : 1 / 2 ≤ Real.cos z := by
    have hsq : z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ h₀ (hz.trans hr) _
    linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  have hx' := cmin x hx (hxy.trans hy)
  have hy' := cmin y (hx.trans hxy) hy
  have cosDiff : |Real.cos x - Real.cos y| ≤ r * (y - x) := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul]
    have h₁ := Real.abs_sin_le_abs (x := (x + y) / 2)
    have h₂ := Real.abs_sin_le_abs (x := (x - y) / 2)
    rw [abs_of_nonneg (show 0 ≤ (x + y) / 2 by linarith)] at h₁
    rw [abs_of_nonpos (show (x - y) / 2 ≤ 0 by linarith)] at h₂
    norm_num
    nlinarith only [mul_le_mul h₁ h₂ (abs_nonneg _) (show 0 ≤ (x + y) / 2 by linarith),
      mul_nonneg (show 0 ≤ r - (x + y) / 2 by linarith) (sub_nonneg.mpr hxy)]
  have den : 1 / 4 ≤ Real.cos x * Real.cos y := by
    nlinarith only [mul_le_mul hx' hy' (by norm_num) (by linarith)]
  have pos : 0 < Real.cos x * Real.cos y := by linarith
  rw [div_sub_div _ _ (by linarith : Real.cos x ≠ 0) (by linarith : Real.cos y ≠ 0),
    one_mul, mul_one, abs_div, abs_of_pos pos, abs_sub_comm, div_le_iff₀ pos]
  apply cosDiff.trans
  nlinarith only [mul_le_mul_of_nonneg_left den
    (mul_nonneg (show 0 ≤ 4 * r by linarith) (sub_nonneg.mpr hxy))]

private theorem cappedSecant_variation {τ d x y : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1 / 2)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |cappedSecant τ x - cappedSecant τ y| ≤ 8 * d * |x-y| +
      8 * τ * |max 0 (x-d) - max 0 (y-d)| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm (cappedSecant τ y), abs_sub_comm y, abs_sub_comm (max 0 (y-d))]
      using this hy hx (le_of_not_ge hxy)
  let a := min x τ
  let b := min y τ
  have ha : 0 ≤ a := le_min hx ht
  have hab : a ≤ b := min_le_min_right _ hxy
  have hb : b ≤ τ := min_le_right ..
  have diff : b - a ≤ y - x := by
    dsimp [b, a]; rcases le_total τ x with h | h
    · rw [min_eq_right h, min_eq_right (h.trans hxy)]; linarith
    · rw [min_eq_left h]; linarith [min_le_left y τ]
  change |(1 / Real.cos a - 1) - (1 / Real.cos b - 1)| ≤ _
  rw [sub_sub_sub_cancel_right, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have hm : max 0 (x-d) ≤ max 0 (y-d) := max_le_max le_rfl (sub_le_sub_right hxy d)
  rw [abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
  by_cases h : b ≤ 2 * d
  · have lip := secant_lipschitz ha hab (le_rfl (a := b)) (hb.trans ht')
    have u := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab)
    have v := mul_le_mul_of_nonneg_left diff hd
    nlinarith only [lip, u, v, mul_nonneg ht (sub_nonneg.mpr hm)]
  · have yd : d ≤ y := by linarith [min_le_left y τ]
    have gap : b - a ≤ 2 * (max 0 (y-d) - max 0 (x-d)) := by
      rw [max_eq_right (sub_nonneg.mpr yd)]
      rcases le_total d x with t | t
      · rw [max_eq_right (sub_nonneg.mpr t)]; linarith
      · rw [max_eq_left (sub_nonpos.mpr t)]; linarith [min_le_left y τ]
    have lip := secant_lipschitz ha hab hb ht'
    nlinarith only [lip, mul_le_mul_of_nonneg_left gap ht, mul_nonneg hd (sub_nonneg.mpr hxy)]

/-- A smooth phase speed on the completed packing, capped at level `τ`. -/
def gridPhaseSpeed {ι : Type*} (tile : ι → UnitSquare) (τ : ℝ) : Point → ℝ :=
  averagedTileField tile (fun i => cappedSecant τ (tile i).inclination)

theorem cappedSecant_bounds (q : UnitSquare) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ cappedSecant τ q.inclination ∧ cappedSecant τ q.inclination ≤ τ ^ 2 := by
  let a := min q.inclination τ
  have ha : 0 ≤ a := le_min q.inclination_nonneg hτ
  have hp : a ≤ Real.pi / 4 := (min_le_left ..).trans q.inclination_le
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨sub_nonneg.mpr ((one_le_div hc).mpr (Real.cos_le_one _)),
    (AboveInt.inv_cos_sub_one_le_sq ha hp).trans (pow_le_pow_left₀ ha (min_le_right ..) 2)⟩

theorem contDiff_gridPhaseSpeed {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ) :
    ContDiff ℝ ∞ (gridPhaseSpeed tile τ) :=
  contDiff_averagedTileField tile hd _ (sq_nonneg τ) (fun i => by
    rw [abs_of_nonneg (cappedSecant_bounds (tile i) ht).1]
    exact (cappedSecant_bounds (tile i) ht).2)

/-- The capped speed is everywhere bounded by the square of its transport scale. -/
theorem abs_gridPhaseSpeed_le {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ)
    (p : Point) : |gridPhaseSpeed tile τ p| ≤ τ ^ 2 := by
  let f := fun i => cappedSecant τ (tile i).inclination
  have bound (i) : |f i| ≤ τ ^ 2 := by
    rw [abs_of_nonneg (cappedSecant_bounds _ ht).1]
    exact (cappedSecant_bounds _ ht).2
  simpa [gridPhaseSpeed, f] using averagedTileField_error_le tile hd f (sq_nonneg τ)
    bound p (v := 0) (sq_nonneg τ) (fun i _ => by simpa using bound i)

/-- On an incoming exterior section, zero averaged inclination gives zero phase speed.
The upper bound also supplies the transverse projection control for the speed. -/
theorem gridPhaseSpeed_mem {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) {τ : ℝ} (ht : 0 ≤ τ)
    (p : Point) : gridPhaseSpeed tile τ p ∈ Icc 0 (τ * averagedInclination tile p) := by
  let f := fun i => cappedSecant τ (tile i).inclination
  have pos (x : Point) : 0 ≤ tileField tile f x := tsum_nonneg fun i =>
    indicator_nonneg (fun _ _ => (cappedSecant_bounds (tile i) ht).1) x
  have ub (i) : f i ≤ τ * (tile i).inclination := by
    let a := min (tile i).inclination τ
    have ha : 0 ≤ a := le_min (tile i).inclination_nonneg ht
    have h := AboveInt.inv_cos_sub_one_le_sq ha ((min_le_left ..).trans (tile i).inclination_le)
    apply h.trans
    rw [sq]
    exact mul_le_mul (min_le_right ..) (min_le_left ..) ha ht
  have ubraw (x : Point) : tileField tile f x ≤
      τ * tileField tile (fun i => (tile i).inclination) x := by
    by_cases covered : ∃ i, x ∈ (tile i).openTile
    · obtain ⟨i, hi⟩ := covered
      simpa only [tileField_of_mem tile hd _ hi] using ub i
    · simp [tileField_of_outside tile _ (not_exists.mp covered)]
  have int₁ := integrable_kernel_mul_tileField tile hd f (sq_nonneg τ) (fun i => by
    rw [abs_of_nonneg (cappedSecant_bounds (tile i) ht).1]; exact (cappedSecant_bounds _ ht).2) p
  have int₂ := integrable_kernel_mul_tileField tile hd _ (by positivity : 0 ≤ Real.pi / 4)
    (fun i => (tile i).abs_inclination_le) p
  change 0 ≤ averagedTileField tile f p ∧ _
  simp only [averagedTileField_eq, averagedInclination, gridPhaseSpeed, ← integral_const_mul]
  refine ⟨integral_nonneg (fun z => mul_nonneg (orientationKernel_nonneg _) (pos z)), ?_⟩
  apply integral_mono int₁ (int₂.const_mul τ)
  intro z
  exact (mul_le_mul_of_nonneg_left (ubraw z) (orientationKernel_nonneg _)).trans_eq (by ring)

private theorem exists_gridPhaseSpeed_local_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ η → ∀ z : Point,
      let U := (⋃ i, (tile i).closedTile)ᶜ
      ‖fderiv ℝ (gridPhaseSpeed tile (Real.sqrt ε)) z‖ ≤ C *
        (ε * (localWaste U 10 z).toReal + Real.sqrt ε *
          (localWaste (U \ AboveInt.slitSet ε) 10 z).toReal) := by
  obtain ⟨J, hJ, geom⟩ := exists_orientationDist_le_localWaste.{0}
  obtain ⟨η, D, hη, hD, slit⟩ := AboveInt.exists_slit_orientation_stability.{0}
  obtain ⟨M, hm⟩ := (hasCompactSupport_orientationKernel.fderiv ℝ).exists_bound_of_continuous
    (contDiff_orientationKernel.continuous_fderiv (by simp))
  let A := ∫ x, ‖fderiv ℝ orientationKernel x‖
  have ha : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hm₀ : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  let C₁ := A * (8 * AboveInt.slitThresholdConst * J) + M
  let C₂ := A * (8 * D)
  have c₁ : 0 ≤ C₁ := by dsimp [C₁, AboveInt.slitThresholdConst]; positivity
  have c₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂ + 1, min η (1 / 4), by positivity, lt_min hη (by norm_num), ?_⟩
  intro ι tile hd ε he het z U
  let w := (localWaste U 10 z).toReal
  let v := (localWaste (U \ AboveInt.slitSet ε) 10 z).toReal
  let τ := Real.sqrt ε
  let d := AboveInt.slitThresholdConst * ε
  let f := fun i => cappedSecant τ (tile i).inclination
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have ht : 0 ≤ τ := Real.sqrt_nonneg _
  have sq : τ ^ 2 = ε := Real.sq_sqrt he
  have small : τ ≤ 1 / 2 := by nlinarith [het.trans (min_le_right ..)]
  have hcut : 0 ≤ d := by dsimp [d, AboveInt.slitThresholdConst]; positivity
  have osc (i j : ι) (hi : (disk z 4 ∩ (tile i).closedTile).Nonempty)
      (hj : (disk z 4 ∩ (tile j).closedTile).Nonempty) :
      |f i - f j| ≤ 8 * d * (J * w) + 8 * τ * (D * v) := by
    have angular := (abs_inclination_sub_le (tile i) (tile j)).trans (geom ι tile hd z i j hi hj)
    apply (cappedSecant_variation ht small hcut (tile i).inclination_nonneg
      (tile j).inclination_nonneg).trans
    apply add_le_add (mul_le_mul_of_nonneg_left angular (by positivity))
    exact mul_le_mul_of_nonneg_left (slit ι tile hd he (het.trans (min_le_left ..)) z i j hi hj)
      (by positivity)
  have grad := norm_fderiv_averagedTileField_le tile hd f he (fun i => by
    dsimp only [f]; rw [abs_of_nonneg (cappedSecant_bounds _ ht).1, ← sq]
    exact (cappedSecant_bounds _ ht).2) z (by positivity) osc hm₀ hm
  change ‖fderiv ℝ (averagedTileField tile f) z‖ ≤ _
  apply grad.trans
  change A * (8 * d * (J * w) + 8 * τ * (D * v)) + M * ε * w ≤ (C₁ + C₂ + 1) * (ε * w + τ * v)
  have one := mul_le_mul_of_nonneg_right (show C₁ ≤ C₁ + C₂ + 1 by linarith) (mul_nonneg he hw)
  have two := mul_le_mul_of_nonneg_right (show C₂ ≤ C₁ + C₂ + 1 by linarith) (mul_nonneg ht hv)
  dsimp only [C₁, C₂, d] at *
  nlinarith only [one, two]

/-- Local uncovered areas integrate to the disk area times the global waste.
Restricting to points outside the slits gives the corresponding upper bound. -/
theorem local_slit_masses {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (hl : 0 ≤ L) (r : ℝ) :
    let U := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ
    let w := fun (A : Set Point) (p : Point) => (localWaste A 10 p).toReal
    let V := U \ AboveInt.slitSet r
    Integrable (w U) ∧ Integrable (w V) ∧
      (∫ p, w U p) = (diskArea 10).toReal * P.waste ∧
      (∫ p, w V p) ≤ (diskArea 10).toReal * AboveInt.nonSlitWaste P r := by
  intro U w V
  have vol : volume U = ENNReal.ofReal P.waste := P.volume_pinwheelCompletion_uncovered hl
  have fu : volume U ≠ ⊤ := vol ▸ ENNReal.ofReal_ne_top
  have fv : volume V ≠ ⊤ := ne_top_of_le_ne_top fu (measure_mono sdiff_subset)
  have hY : (volume V).toReal ≤ AboveInt.nonSlitWaste P r := by
    apply ENNReal.toReal_mono _ (measure_mono (pinwheel_uncovered_offSlit_subset P hl))
    exact ne_top_of_le_ne_top (P.volume_uncovered hl ▸ ENNReal.ofReal_ne_top)
      (measure_mono sdiff_subset)
  have iw (S : Set Point) (fin : volume S ≠ ⊤) : Integrable (w S) :=
    integrable_toReal_of_lintegral_ne_top (measurable_localWaste S 10).aemeasurable (by
      rw [lintegral_localWaste]; exact ENNReal.mul_ne_top (diskArea_ne_top _) fin)
  have mass (S : Set Point) : (∫ z, w S z) = (diskArea 10).toReal * (volume S).toReal := by
    rw [show (∫ z, w S z) = _ from integral_toReal (measurable_localWaste S 10).aemeasurable
      (Filter.Eventually.of_forall fun z => (localWaste_ne_top S 10 z).lt_top),
      lintegral_localWaste, ENNReal.toReal_mul]
  refine ⟨iw _ fu,iw _ fv,?_,?_⟩
  · rw [mass,vol,ENNReal.toReal_ofReal (P.waste_nonneg hl hl)]
  · rw [mass]
    exact mul_le_mul_of_nonneg_left hY ENNReal.toReal_nonneg

/-- At transport scale `√ε` the integrated speed derivative is controlled
by `ε E + √ε Y`, uniformly in the side length and number of tiles. -/
theorem exists_gridPhaseSpeed_gradient_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 ≤ ε → ε ≤ η →
      ∀ P : Packing (Fin n) a a,
      let q := gridPhaseSpeed P.pinwheelCompletion (Real.sqrt ε)
      Integrable (fun z => ‖fderiv ℝ q z‖) ∧
        (∫ z, ‖fderiv ℝ q z‖) ≤ C * (ε * P.waste + Real.sqrt ε * AboveInt.nonSlitWaste P ε) := by
  obtain ⟨C, η, hC, hη, grad⟩ := exists_gridPhaseSpeed_local_bound
  refine ⟨C * ((diskArea 10).toReal + 1), η, by positivity, hη, ?_⟩
  intro n a ε ha he het P q
  let U := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ
  let V := U \ AboveInt.slitSet ε
  let w (S : Set Point) (z : Point) := (localWaste S 10 z).toReal
  obtain ⟨iu,iv,mu,mv⟩ := local_slit_masses P ha ε
  have hd := P.pinwheelCompletion_disjoint ha ha
  let g := fun z => ‖fderiv ℝ q z‖
  have cg : Continuous g := ((contDiff_gridPhaseSpeed _ hd (Real.sqrt_nonneg ε)).continuous_fderiv
    (by simp)).norm
  have dom (z) : g z ≤ C * (ε * w U z + Real.sqrt ε * w V z) := grad _ hd he het z
  have i₁ := iu.const_mul ε
  have i₂ := iv.const_mul (Real.sqrt ε)
  have iDom := (i₁.add i₂).const_mul C
  have ig : Integrable g := iDom.mono' cg.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (show 0 ≤ g z from norm_nonneg _)]
    exact dom z)
  refine ⟨ig, ?_⟩
  have b := integral_mono ig iDom dom
  simp only [Pi.add_apply] at b
  rw [integral_const_mul, integral_add i₁ i₂, integral_const_mul, integral_const_mul,
    mu] at b
  apply b.trans
  have hE := P.waste_nonneg ha ha
  have hY₀ : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  calc
    _ ≤ C * (ε * ((diskArea 10).toReal * P.waste) +
        Real.sqrt ε * ((diskArea 10).toReal * AboveInt.nonSlitWaste P ε)) := by gcongr
    _ = C * (diskArea 10).toReal * (ε * P.waste + Real.sqrt ε * AboveInt.nonSlitWaste P ε) :=
      by ring
    _ ≤ _ := by gcongr; linarith

/-- A smooth transport cutoff applied to the averaged speed at level `h ε`. -/
def gridPhaseGate {ι : Type*} (tile : ι → UnitSquare) (ε h : ℝ) (p : Point) : ℝ :=
  saturationBump (gridPhaseSpeed tile (Real.sqrt ε) p / (h * ε))

/-- The transport cutoff has gradient cost `E + Y / √ε` for every fixed
positive level. The factor on the ordinary waste stays bounded as `ε → 0`. -/
theorem exists_gridPhaseGate_gradient_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε h : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η → 0 < h →
      ∀ P : Packing (Fin n) a a,
      let gate := gridPhaseGate P.pinwheelCompletion ε h
      Integrable (fun z => ‖fderiv ℝ gate z‖) ∧
        (∫ z, ‖fderiv ℝ gate z‖) ≤ C / h * (P.waste + AboveInt.nonSlitWaste P ε / Real.sqrt ε) := by
  obtain ⟨C, η, hC, hη, speed⟩ := exists_gridPhaseSpeed_gradient_bound
  have hχ : ContDiff ℝ 1 (saturationBump : ℝ → ℝ) := saturationBump.contDiff
  obtain ⟨L, lip⟩ :=
    hχ.lipschitzWith_of_hasCompactSupport saturationBump.hasCompactSupport one_ne_zero
  refine ⟨((L : ℝ) + 1) * C, η, by positivity, hη, ?_⟩
  intro n a ε h ha he het hh P gate
  let q := gridPhaseSpeed P.pinwheelCompletion (Real.sqrt ε)
  have hq := contDiff_gridPhaseSpeed _ (P.pinwheelCompletion_disjoint ha ha) (Real.sqrt_nonneg ε)
  have hgate : ContDiff ℝ ∞ gate := saturationBump.contDiff.comp (hq.div_const (h * ε))
  have scale := mul_pos hh he
  have pt (z) : ‖fderiv ℝ gate z‖ ≤ ((L : ℝ) + 1) / (h * ε) * ‖fderiv ℝ q z‖ := by
    have deriv := ((hχ.differentiable_one (q z / (h * ε))).hasDerivAt.comp
      (q z) ((hasDerivAt_id' (q z)).div_const (h * ε))).comp_hasFDerivAt z
      ((hq.differentiable (by simp) z).hasFDerivAt)
    have dif : fderiv ℝ gate z = (_root_.deriv saturationBump (q z / (h * ε)) *
        (1 / (h * ε))) • fderiv ℝ q z := deriv.fderiv
    rw [dif, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr scale)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hb := norm_deriv_le_of_lipschitz lip (x₀ := q z / (h * ε))
    rw [Real.norm_eq_abs] at hb
    calc
      _ ≤ ((L : ℝ) + 1) * (1 / (h * ε)) := by gcongr; linarith
      _ = _ := by ring
  obtain ⟨iq, b⟩ := speed ha he.le het P
  have dom := iq.const_mul (((L : ℝ) + 1) / (h * ε))
  have ig : Integrable (fun p => ‖fderiv ℝ gate p‖) := dom.mono'
    (hgate.continuous_fderiv (by simp)).norm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact pt z)
  refine ⟨ig, ?_⟩
  have bd := integral_mono ig dom pt
  rw [integral_const_mul] at bd
  apply bd.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  have rt := Real.sqrt_pos_of_pos he
  calc
    _ = ((L : ℝ) + 1) / (h * (Real.sqrt ε) ^ 2) *
        (C * ((Real.sqrt ε) ^ 2 * P.waste + Real.sqrt ε * AboveInt.nonSlitWaste P ε)) := by
      rw [Real.sq_sqrt he.le]
    _ = _ := by field_simp [hh.ne', rt.ne']

/-- Wherever the selected gate is active on a tile, the cap has not been
reached. This identifies the correct transport speed on the tile. -/
theorem inclination_lt_sqrt_of_gridPhaseGate_ne_zero {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1) (i : ι) (p : Point) (hp : p ∈ (tile i).closedTile)
    (active : gridPhaseGate tile ε (orientationKernelHeight / 16) p ≠ 0) :
    (tile i).inclination < Real.sqrt ε := by
  have ht := Real.sqrt_nonneg ε
  have hcap (j) := cappedSecant_bounds (tile j) ht
  have lower := orientationKernelHeight_mul_le_averagedTileField tile hd
    (fun j => cappedSecant (Real.sqrt ε) (tile j).inclination) (sq_nonneg _)
    (fun j => by rw [abs_of_nonneg (hcap j).1]; exact (hcap j).2) (fun j => (hcap j).1) i p hp
  change _ ≤ gridPhaseSpeed tile (Real.sqrt ε) p at lower
  by_contra! outside
  rw [cappedSecant, min_eq_right outside] at lower
  have sec := GridTile.sq_div_four_le_secant_sub_one (θ := Real.sqrt ε)
    (by rw [abs_of_nonneg ht]; exact (Real.sqrt_le_one).mpr hes)
  rw [Real.sq_sqrt he.le] at sec
  apply active
  apply saturationBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  apply le_trans _ (le_abs_self _)
  change 2 ≤ _ / _
  rw [le_div_iff₀ (mul_pos (div_pos orientationKernelHeight_pos (by norm_num)) he)]
  nlinarith only [lower, mul_le_mul_of_nonneg_left sec orientationKernelHeight_pos.le,
    mul_nonneg orientationKernelHeight_pos.le he.le]

/-- On a tile below the cap, averaging changes the exact excess secant speed
by at most the transport scale times the local waste. This holds on its boundary as well. -/
theorem exists_gridPhaseSpeed_secant_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 → ∀ i p, p ∈ (tile i).closedTile →
      (tile i).inclination ≤ Real.sqrt ε →
        |gridPhaseSpeed tile (Real.sqrt ε) p - (1 / Real.cos (tile i).inclination - 1)| ≤
          C * Real.sqrt ε * (localWaste (⋃ k, (tile k).closedTile)ᶜ 10 p).toReal := by
  obtain ⟨J, hJ, geom⟩ := exists_orientationDist_le_localWaste.{0}
  refine ⟨16 * J + orientationKernelHeight, by positivity [orientationKernelHeight_pos], ?_⟩
  intro ι tile hd ε he hes i p hp inc
  let τ := Real.sqrt ε
  let f := fun k => cappedSecant τ (tile k).inclination
  let w := (localWaste (⋃ k, (tile k).closedTile)ᶜ 10 p).toReal
  have ht : 0 ≤ τ := Real.sqrt_nonneg _
  have sq : τ ^ 2 = ε := Real.sq_sqrt he.le
  have small : τ ≤ 1 / 2 := by nlinarith
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hpi : (disk p 4 ∩ (tile i).closedTile).Nonempty :=
    ⟨p, Metric.mem_ball_self (by norm_num), hp⟩
  have near (j) (hj : (disk p 4 ∩ (tile j).closedTile).Nonempty) :
      |f j - f i| ≤ 16 * τ * (J * w) := by
    have a := (abs_inclination_sub_le (tile j) (tile i)).trans (geom ι tile hd p j i hj hpi)
    have v := cappedSecant_variation ht small ht (tile j).inclination_nonneg
      (tile i).inclination_nonneg
    have clip : |max 0 ((tile j).inclination - τ) - max 0 ((tile i).inclination - τ)| ≤
        |(tile j).inclination - (tile i).inclination| := by
      simpa using abs_max_sub_max_le_max (0 : ℝ) ((tile j).inclination - τ) 0
        ((tile i).inclination - τ)
    have m := mul_le_mul_of_nonneg_left a ht
    have m' := mul_le_mul_of_nonneg_left (clip.trans a) ht
    dsimp only [f]
    nlinarith only [v, m, m']
  have bound (j) : |f j| ≤ τ ^ 2 := by
    rw [abs_of_nonneg (cappedSecant_bounds (tile j) ht).1]; exact (cappedSecant_bounds _ ht).2
  have b := averagedTileField_error_le tile hd f (sq_nonneg τ) bound p (by positivity) near
  have eqn : f i = 1 / Real.cos (tile i).inclination - 1 := by
    dsimp only [f, cappedSecant]; rw [min_eq_left inc]
  change |averagedTileField tile f p - _| ≤ _
  rw [← eqn]
  apply b.trans
  have pt : |f i| ≤ τ := (bound i).trans (by nlinarith [mul_nonneg ht (show 0 ≤ 1 - τ by linarith)])
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pt orientationKernelHeight_pos.le) hw
  change 16 * τ * (J * w) + orientationKernelHeight * |f i| * w ≤ _
  nlinarith only [c]

end SquarePacking.WastedSpace
