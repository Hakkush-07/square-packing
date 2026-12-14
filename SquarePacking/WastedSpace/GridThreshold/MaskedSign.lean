module

public import SquarePacking.WastedSpace.GridThreshold.AxialPacking
import SquarePacking.Transport.SectionGeometry
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! # The masked sign when the slit misses the ends of both tile projections

On a line in either coordinate the opposite coordinate ranges over at most
one full period plus `sec θ - 1`. When a slit misses the overhang of the
tile's projection, its transverse cost is therefore at most `ε (sec θ - 1)`
above its period mean.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.GridTile

private def slit (ε : ℝ) : Set ℝ := {t | Int.fract t < ε}

private theorem measurable_slit (ε : ℝ) : MeasurableSet (slit ε) :=
  measurableSet_lt measurable_fract measurable_const

theorem slit_on_period (x : ℝ) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) :
    volume.real (Icc x (x + 1) ∩ {t : ℝ | Int.fract t < ε}) = ε := by
  change volume.real (Icc x (x + 1) ∩ slit ε) = ε
  let m := (slit ε).indicator (fun _ => (1 : ℝ))
  have per : Function.Periodic m 1 := by
    intro t; simp [m, slit, Set.indicator, Int.fract_add_one]
  have red : Ico (0 : ℝ) 1 ∩ slit ε = Ico 0 ε := by
    ext t
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht.1, by simpa [slit, Int.fract_eq_self.mpr ht] using h⟩
    · intro ht
      have hu : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans he'⟩
      exact ⟨hu, by simpa [slit, Int.fract_eq_self.mpr hu] using ht.2⟩
  have hx := per.intervalIntegral_add_eq x 0
  rw [zero_add, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc] at hx
  dsimp only [m] at hx
  rw [setIntegral_indicator (measurable_slit ε), setIntegral_indicator (measurable_slit ε), red,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    measureReal_def (s := Ico 0 ε), Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal he] at hx
  exact hx

private theorem period_plus {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₁ : ∀ t, p t ≤ 1) (x : ℝ) {l : ℝ} (hl : 1 ≤ l) :
    (∫ t in Icc x (x + l), p t) ≤ (∫ t in (0 : ℝ)..1, p t) + (l - 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable x (x + 1))
      (hp.intervalIntegrable (x + 1) (x+l)), per.intervalIntegral_add_eq x 0, zero_add]
  apply add_le_add le_rfl
  have b := intervalIntegral.integral_mono_on (μ := volume) (show x + 1 ≤ x+l by linarith)
    (hp.intervalIntegrable ..) intervalIntegrable_const (fun t _ => h₁ t)
  simpa [sub_sub_sub_cancel_right] using b

/-- Compare a weighted vertical slit with its mean, using the actual sections
of the closed tile. The margin condition places all its contributing
abscissas in one period. -/
private theorem transverse_slit {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (q : UnitSquare) (hc : 0 < Real.cos q.angle) {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (margin : ∀ z ∈ q.closedTile, z.1 ∈ slit ε →
      z.1 ∈ Icc (q.center.1 - 1 / 2) (q.center.1 - 1 / 2 + 1)) :
    (∫ z in q.closedTile, ((slit ε).indicator (fun _ => (1 : ℝ)) z.1) * p z.2) ≤
      ε * ((∫ t in (0 : ℝ)..1, p t) + (1 / Real.cos q.angle - 1)) := by
  let m := (slit ε).indicator (fun _ => (1 : ℝ))
  let f := fun z : Point => m z.1 * p z.2
  let mu := ∫ t in (0 : ℝ)..1, p t
  let len := 1 / Real.cos q.angle
  let l := q.center.1 - 1 / 2
  let A := Icc l (l + 1) ∩ slit ε
  let B := mu + (len - 1)
  have len₁ : 1 ≤ len := (one_le_div hc).mpr (Real.cos_le_one _)
  have mB : 0 ≤ B := add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun t _ => h₀ t)
    (sub_nonneg.mpr len₁)
  have hA : MeasurableSet A := measurableSet_Icc.inter (measurable_slit ε)
  have bounded (x : ℝ) : 0 ≤ m x ∧ m x ≤ 1 := by by_cases h : x ∈ slit ε <;> simp [m, h]
  have mf : Measurable f := ((measurable_const.indicator (measurable_slit ε)).comp
    measurable_fst).mul (hp.measurable.comp measurable_snd)
  have hi : IntegrableOn f q.closedTile := IntegrableOn.of_bound (by simp) mf.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (bounded z.1).1 (h₀ _))]
      exact (mul_le_mul_of_nonneg_right (bounded z.1).2 (h₀ _)).trans (by simpa using h₁ z.2))
  have hq := q.isClosed_closedTile.measurableSet
  let F := q.closedTile.indicator f
  have hF : Integrable F := (integrable_indicator_iff hq).mpr hi
  have hprod : Integrable F ((volume : Measure ℝ).prod volume) := hF
  change (∫ z in q.closedTile, f z) ≤ ε * B
  rw [← integral_indicator hq]
  change (∫ z, F z ∂(volume : Measure ℝ).prod volume) ≤ _
  rw [integral_prod _ hprod]
  have hdom : Integrable (A.indicator fun _ => B) := (integrable_indicator_iff hA).mpr
    (integrableOn_const (ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono inter_subset_left)))
  have mono : (∫ x, ∫ y, F (x, y)) ≤ ∫ x, A.indicator (fun _ => B) x := by
    apply integral_mono hprod.integral_prod_left hdom
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      let v := (Real.sin q.angle * (x - q.center.1) - 1 / 2) / Real.cos q.angle + q.center.2
      have sub (y : ℝ) (hxy : (x, y) ∈ q.closedTile) : y ∈ Icc v (v + len) := by
        have h := hxy.2
        dsimp [UnitSquare.coord] at h
        rcases h with ⟨h, h'⟩
        dsimp [v, len]
        constructor
        · rw [← le_sub_iff_add_le, div_le_iff₀ hc]; linarith
        · rw [show _ + q.center.2 + 1 / Real.cos q.angle =
              (Real.sin q.angle * (x-q.center.1) + 1 / 2) / Real.cos q.angle + q.center.2 by
              field_simp; ring, ← sub_le_iff_le_add, le_div_iff₀ hc]
          linarith
      have comp : (∫ y, F (x, y)) ≤ ∫ y, (Icc v (v + len)).indicator p y := by
        apply integral_mono_of_nonneg (ae_of_all _ fun y => by
          dsimp [F, f]; apply Set.indicator_nonneg (fun z _ => mul_nonneg (bounded _).1 (h₀ _)))
          ((integrable_indicator_iff measurableSet_Icc).mpr hp.continuousOn.integrableOn_Icc)
        apply ae_of_all
        intro y
        by_cases hxy : (x, y) ∈ q.closedTile
        · simp [F, f, m, indicator_of_mem hxy, indicator_of_mem hx.2, indicator_of_mem (sub y hxy)]
        · simp only [F, indicator_of_notMem hxy]
          exact Set.indicator_nonneg (fun y _ => h₀ y) _
      rw [integral_indicator measurableSet_Icc] at comp
      exact comp.trans (period_plus hp per h₁ v len₁)
    · rw [indicator_of_notMem hx]
      have eqz (y : ℝ) : F (x, y) = 0 := by
        by_cases hit : (x, y) ∈ q.closedTile
        · have out : x ∉ slit ε := fun h => hx ⟨margin _ hit h, h⟩
          simp [F, f, m, indicator_of_mem hit, indicator_of_notMem out]
        · simp [F, indicator_of_notMem hit]
      simp [eqz]
  have lengthA : volume.real A = ε := slit_on_period l he he'
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, lengthA] at mono
  exact mono

private theorem projection_margin {ε α : ℝ} (q : UnitSquare) (hs : |Real.sin q.angle| ≤ α)
    (far : ∀ j : ℤ, ε + α / 2 ≤ |q.center.1 - 1 / 2 - j|) :
    ∀ z ∈ q.closedTile, z.1 ∈ slit ε → z.1 ∈ Icc (q.center.1 - 1 / 2) (q.center.1 - 1 / 2 + 1) := by
  intro z hz hslit
  have u : |(q.coord z).1| ≤ 1 / 2 := abs_le.mpr hz.1
  have v : |(q.coord z).2| ≤ 1 / 2 := abs_le.mpr hz.2
  have hd := congrArg Prod.fst (q.verticalLine_coord z)
  change q.center.1 + (q.coord z).1 * Real.cos q.angle - (q.coord z).2 * Real.sin q.angle =
    z.1 at hd
  have hα : 0 ≤ α := (abs_nonneg _).trans hs
  have hwidth : |z.1 - q.center.1| ≤ 1 / 2 + α / 2 := calc
    _ = |(q.coord z).1 * Real.cos q.angle - (q.coord z).2 * Real.sin q.angle| := by
      rw [← hd]; ring_nf
    _ ≤ _ := abs_sub ..
    _ ≤ _ := by rw [abs_mul, abs_mul]; nlinarith only
                  [mul_le_mul u (Real.abs_cos_le_one q.angle) (abs_nonneg _) (by norm_num),
                   mul_le_mul v hs (abs_nonneg _) (by norm_num)]
  have lo := Int.floor_le z.1
  have hi : z.1 - ⌊z.1⌋ < ε := hslit
  rw [abs_le] at hwidth
  constructor
  · by_contra! h
    have f := far ⌊z.1⌋
    have lt : |q.center.1 - 1 / 2 - ⌊z.1⌋| < ε + α / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · by_contra! h
    have f := far (⌊z.1⌋-1)
    push_cast at f
    have lt : |q.center.1 - 1 / 2 - (⌊z.1⌋ - 1)| < ε + α / 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- The masked sign for tiles whose two projection endpoints stay away from
the slits. The centre can lie near a grid line in either coordinate. -/
theorem gridTest_mass_near_of_separated {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200)
    (q : UnitSquare) (ha : q.inclination ≤ 1 / 100) (near : nearGridLine q)
    (farX : ∀ j : ℤ, ε + q.inclination / 2 ≤ |q.center.1 - 1 / 2 - j|)
    (farY : ∀ j : ℤ, ε + q.inclination / 2 ≤ |q.center.2 - 1 / 2 - j|) :
    1 ≤ ∫ z in q.closedTile, gridTest ε p z := by
  let m := (slit ε).indicator (fun _ => (1 : ℝ))
  let u := fun z : Point => m z.1 * p z.2
  let v := fun z : Point => m z.2 * p z.1
  let h := fun z : Point => p z.1 + p z.2
  let μ := ∫ t in (0 : ℝ)..1, p t
  let d := 1 / Real.cos q.inclination - 1
  let b := 1 - ε
  have hb : 0 < b := by dsimp [b]; linarith
  have e₁ : ε < 1 := by linarith
  have c : Real.cos q.canonical.angle = Real.cos q.inclination := by
    change Real.cos q.signedAngle = _
    rw [← q.abs_signedAngle, Real.cos_abs]
  have hc : 0 < Real.cos q.canonical.angle := by
    rw [c]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [q.inclination_nonneg, q.inclination_le, Real.pi_pos]
  have hs : |Real.sin q.canonical.angle| ≤ q.inclination :=
    Real.abs_sin_le_abs.trans_eq q.abs_signedAngle
  have xu : (∫ z in q.closedTile, u z) ≤ ε * (μ + d) := by
    simpa only [UnitSquare.closedTile_canonical, c] using transverse_slit he e₁ q.canonical hc
      hp per h₀ h₁ (projection_margin q.canonical hs farX)
  have yv : (∫ z in q.closedTile, v z) ≤ ε * (μ + d) := by
    have hs' : |Real.sin q.canonical.swapAxes.angle| ≤ q.inclination := by
      simpa only [UnitSquare.swapAxes, Real.sin_neg, abs_neg] using hs
    have c' : Real.cos q.canonical.swapAxes.angle = Real.cos q.canonical.angle := Real.cos_neg _
    have y := transverse_slit he e₁ q.canonical.swapAxes (c' ▸ hc)
      hp per h₀ h₁ (projection_margin q.canonical.swapAxes hs' farY)
    rw [UnitSquare.closedTile_swapAxes, UnitSquare.closedTile_canonical, c', c] at y
    have swap : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
      Measure.measurePreserving_swap
    have changeAxes := swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      v q.closedTile
    exact changeAxes ▸ y
  have zero (t : ℝ) (ht : t ∈ slit ε) : p t = 0 := by
    apply zeroNear ⌊t⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    change t - ⌊t⌋ < ε at ht
    linarith
  have fact (t : ℝ) : b * retainedWeight ε t = 1 - m t := by
    by_cases ht : t ∈ slit ε
    · simp [retainedWeight, not_le.mpr (show Int.fract t < ε from ht), m, ht]
    · simp [retainedWeight, le_of_not_gt (show ¬Int.fract t < ε from ht), m, ht, b, hb.ne']
  have mz (t : ℝ) : m t * p t = 0 := by
    by_cases ht : t ∈ slit ε <;> simp [m, ht, (fun h => zero t h)]
  have meanId : b * retainedMean ε p = μ := by
    unfold retainedMean
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change b * (retainedWeight ε t * p t) = p t
    rw [← mul_assoc, fact, sub_mul, one_mul, mz, sub_zero]
  have clear (z : Point) : b ^ 2 * extraSquareTest ε z * h z = h z - u z - v z := by
    have fa := fact z.1
    have fb := fact z.2
    dsimp only [extraSquareTest, u, v, h]
    rw [show b ^ 2 * (retainedWeight ε z.1 * retainedWeight ε z.2) =
      (b * retainedWeight ε z.1) * (b * retainedWeight ε z.2) by ring, fa, fb]
    linear_combination (m z.2 - 1) * mz z.1 + (m z.1 - 1) * mz z.2
  have scale : 0 < b ^ 2 * (1 + 200 * ε * retainedMean ε p) := by
    have hm : 0 ≤ μ := by change 0 ≤ ∫ _ in (0 : ℝ)..1, _; linarith
    have hm' : 0 ≤ retainedMean ε p := nonneg_of_mul_nonneg_right (meanId.trans_ge hm) hb
    positivity
  let S := b ^ 2 * (1 + 200 * ε * retainedMean ε p)
  have numerator (z : Point) : S * gridTest ε p z =
      b ^ 2 * extraSquareTest ε z + 100 * ε * (h z - u z - v z) := by
    have ne : 1 + 200 * ε * retainedMean ε p ≠ 0 := (pos_of_mul_pos_right scale (sq_nonneg b)).ne'
    rw [← clear]
    dsimp only [S, gridTest, h]
    field_simp
  have hm : Measurable m := measurable_const.indicator (measurable_slit ε)
  have mp : Measurable (retainedWeight ε) :=
    measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
  have bound (t : ℝ) : 0 ≤ m t ∧ m t ≤ 1 := by by_cases ht : t ∈ slit ε <;> simp [m, ht]
  have wb (t : ℝ) : |retainedWeight ε t| ≤ 2 := by
    dsimp [retainedWeight]
    split
    · rw [abs_of_nonneg (inv_nonneg.mpr hb.le), inv_eq_one_div, div_le_iff₀ hb]
      dsimp [b] at *; linarith
    · norm_num
  have iRaw : IntegrableOn (extraSquareTest ε) q.closedTile :=
    IntegrableOn.of_bound (by simp)
      ((mp.comp measurable_fst).mul (mp.comp measurable_snd)).aestronglyMeasurable 4
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, extraSquareTest, abs_mul]
        nlinarith only [mul_le_mul (wb z.1) (wb z.2) (abs_nonneg _) (by norm_num)])
  have ih : IntegrableOn h q.closedTile :=
    IntegrableOn.of_bound (by simp)
      ((hp.measurable.comp measurable_fst).add
        (hp.measurable.comp measurable_snd)).aestronglyMeasurable
      2 (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (add_nonneg (h₀ _) (h₀ _))]
        linarith [h₁ z.1, h₁ z.2])
  have product (x y : ℝ) : ‖m x * p y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (bound _).1 (h₀ _))]
    exact (mul_le_mul_of_nonneg_right (bound _).2 (h₀ _)).trans (by simpa using h₁ y)
  have iu : IntegrableOn u q.closedTile := IntegrableOn.of_bound (by simp)
    ((hm.comp measurable_fst).mul (hp.measurable.comp measurable_snd)).aestronglyMeasurable 1
    (ae_of_all _ fun z => product z.1 z.2)
  have iv : IntegrableOn v q.closedTile := IntegrableOn.of_bound (by simp)
    ((hm.comp measurable_snd).mul (hp.measurable.comp measurable_fst)).aestronglyMeasurable 1
    (ae_of_all _ fun z => product z.2 z.1)
  have intNum := congrArg (fun f : Point → ℝ => ∫ z in q.closedTile, f z) (funext numerator)
  change (∫ z in q.closedTile, S * gridTest ε p z) = ∫ z in q.closedTile,
    b ^ 2 * extraSquareTest ε z + 100 * ε * (h - u - v) z at intNum
  rw [integral_const_mul, integral_add (iRaw.const_mul _) (((ih.sub iu).sub iv).const_mul _),
    integral_const_mul, integral_const_mul] at intNum
  simp only [Pi.sub_apply] at intNum
  rw [integral_sub (f := fun z => h z - u z) (ih.sub iu) iv, integral_sub ih iu] at intNum
  have axial := axial_mass_near_grid_line q hp per h₁ zeroNear hmean ha near
  change q.inclination ^ 2 / 20 ≤ (∫ z in q.closedTile, h z) - 2 * μ at axial
  have axial' := mul_le_mul_of_nonneg_left (show q.inclination ^ 2 / 20 + 2 * b * μ -
    2 * ε * d ≤ (∫ z in q.closedTile, h z) - (∫ z in q.closedTile, u z) -
      (∫ z in q.closedTile, v z) by
      dsimp only [b]; nlinarith only [axial, xu, yv]) (show 0 ≤ 100 * ε by positivity)
  have raw := (le_div_iff₀ (sq_pos_of_pos hb)).mp
    (AboveInt.one_sub_integral_extraSquareTest_le q he e₁)
  change (1 - ∫ z in q.closedTile, extraSquareTest ε z) * b ^ 2 ≤ 2 * ε * d at raw
  have hd : d ≤ q.inclination ^ 2 :=
    AboveInt.inv_cos_sub_one_le_sq q.inclination_nonneg q.inclination_le
  have cost : (2 + 200 * ε) * d ≤ 5 * q.inclination ^ 2 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have saved := mul_le_mul_of_nonneg_left cost he
  apply (le_of_mul_le_mul_left (a := S) · scale)
  rw [mul_one, intNum]
  dsimp only [S]
  rw [← meanId] at axial'
  nlinarith only [raw, axial', saved]

/-- A slit contains the centre phase and a margin of the given width on each side. -/
def slitCoversPhase (ε α t : ℝ) : Prop :=
  ∃ j : ℤ, (j : ℝ) + α ≤ t ∧ t ≤ j + ε - α

private theorem unit_period {f : ℝ → ℝ} (per : Function.Periodic f 1) (x y : ℝ) :
    (∫ t in Icc x (x + 1), f t) = ∫ t in Icc y (y + 1), f t := by
  simpa only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show x ≤ x + 1 by linarith),
    ← intervalIntegral.integral_of_le (show y ≤ y + 1 by linarith)] using
      per.intervalIntegral_add_eq x y

private theorem period_mass_le_of_sections (q : UnitSquare) {f : Point → ℝ}
    (hm : Measurable f) (hn : ∀ z, 0 ≤ f z) {B : ℝ} (bound : ∀ z, f z ≤ B)
    (px : ∀ y, Function.Periodic (fun x => f (x, y)) 1)
    (py : ∀ x, Function.Periodic (fun y => f (x, y)) 1) (l : ℝ)
    (covers : ∀ x ∈ Icc l (l + 1), (∀ y, f (x, y) = 0) ∨
      ∃ v, ∀ y ∈ Icc v (v + 1), (x, y) ∈ q.closedTile) :
    (∫ z in rect 1 1, f z) ≤ ∫ z in q.closedTile, f z := by
  let J := Icc (0 : ℝ) 1
  let g (x : ℝ) := ∫ y in J, f (x, y)
  let A := Icc l (l + 1)
  let F := q.closedTile.indicator f
  have hq := q.isClosed_closedTile.measurableSet
  have int {T : Set Point} (fin : volume T < ⊤) : IntegrableOn f T :=
    IntegrableOn.of_bound fin hm.aestronglyMeasurable B
      (ae_of_all _ fun z => by simpa only [Real.norm_of_nonneg (hn _)] using bound z)
  have iF : Integrable F ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff hq).mpr (int (by simp))
  have shift : Function.Periodic g 1 := by
    intro x
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun y _ => px y x
  have prodInt {u v : ℝ} : Integrable f ((volume.restrict (Icc u v)).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    apply int
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have first : (∫ z in rect 1 1, f z) = ∫ x in A, g x := by
    change (∫ z in J ×ˢ J, f z) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ prodInt]
    exact (by simpa only [zero_add] using unit_period shift 0 l)
  have ig : IntegrableOn g A := (prodInt (u := l) (v := l + 1)).integral_prod_left
  rw [first, ← integral_indicator measurableSet_Icc, ← integral_indicator hq]
  change _ ≤ ∫ z, F z ∂(volume : Measure ℝ).prod volume
  rw [integral_prod _ iF]
  apply integral_mono_ae ((integrable_indicator_iff measurableSet_Icc).mpr ig) iF.integral_prod_left
  filter_upwards [iF.prod_right_ae] with x ix
  have nonneg (y : ℝ) : 0 ≤ F (x, y) := Set.indicator_nonneg (fun z _ => hn z) _
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    rcases covers x hx with zero | ⟨v, full⟩
    · change (∫ y in J, f (x, y)) ≤ _
      simp only [zero, integral_zero]
      exact integral_nonneg nonneg
    · have eqv : g x = ∫ y in Icc v (v + 1), f (x, y) := by
        simpa only [zero_add] using unit_period (py x) 0 v
      rw [eqv, ← integral_indicator measurableSet_Icc]
      apply integral_mono_of_nonneg
        (ae_of_all _ (fun y => Set.indicator_nonneg (fun t _ => hn (x, t)) y)) ix
      apply ae_of_all
      intro y
      change (Icc v (v + 1)).indicator (fun t => f (x, t)) y ≤ F (x, y)
      by_cases hy : y ∈ Icc v (v + 1)
      · simp only [indicator_of_mem hy, F, indicator_of_mem (full y hy), le_refl]
      · rw [indicator_of_notMem hy]; exact nonneg y
  · rw [indicator_of_notMem hx]; exact integral_nonneg nonneg

private theorem sign_of_vertical_slit {ε α : ℝ} (he : ε < 1) (ha : 0 < α) (q : UnitSquare)
    (hc : 0 < Real.cos q.angle)
    (width : (1 - Real.cos q.angle + |Real.sin q.angle|) / 2 ≤ α)
    (covered : slitCoversPhase ε α (q.center.1 - 1 / 2)) {f : Point → ℝ}
    (hm : Measurable f) (hn : ∀ z, 0 ≤ f z) {B : ℝ} (ub : ∀ z, f z ≤ B)
    (px : ∀ y, Function.Periodic (fun x => f (x, y)) 1)
    (py : ∀ x, Function.Periodic (fun y => f (x, y)) 1)
    (zero : ∀ x ∈ slit ε, ∀ y, f (x, y) = 0) :
    (∫ z in rect 1 1, f z) ≤ ∫ z in q.closedTile, f z := by
  obtain ⟨j, hj, hj'⟩ := covered
  apply period_mass_le_of_sections q hm hn ub px py (q.center.1 - 1 / 2)
  intro x hx
  have slitMem (t : ℝ) (z : ℤ) (lo : (z : ℝ) ≤ t) (hi : t < z + ε) : t ∈ slit ε := by
    change t - ⌊t⌋ < ε
    rw [Int.floor_eq_iff.mpr ⟨lo, by linarith⟩]
    linarith
  by_cases hl : x < q.center.1 - (Real.cos q.angle - |Real.sin q.angle|) / 2
  · exact Or.inl (zero x (slitMem _ j (by linarith [hx.1]) (by linarith)))
  by_cases hu : q.center.1 + (Real.cos q.angle - |Real.sin q.angle|) / 2 < x
  · apply Or.inl
    apply zero x (slitMem x (j+1) ?_ ?_) <;> push_cast <;> linarith [hx.2]
  apply Or.inr
  let c := Real.cos q.angle
  let s := Real.sin q.angle
  let v := q.center.2 + (x - q.center.1) * s / c - 1 / 2
  refine ⟨v, fun y hy => ?_⟩
  let t := y - v - 1 / 2
  have ht : |t| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [t]; linarith [hy.1], by dsimp [t]; linarith [hy.2]⟩
  have dx : |x - q.center.1| ≤ (c - |s|) / 2 :=
    abs_le.mpr ⟨by dsimp [c,s]; linarith, by dsimp [c,s]; linarith⟩
  have yid : y - q.center.2 = (x - q.center.1) * s / c + t := by dsimp [t, v]; ring
  have ident : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have xcoord : (q.coord (x, y)).1 = ((x - q.center.1) + t * s * c) / c := by
    change (x - q.center.1) * c + (y - q.center.2) * s = _
    rw [yid]
    field_simp [show c ≠ 0 from hc.ne']
    linear_combination (x - q.center.1) * ident
  have ycoord : (q.coord (x, y)).2 = t * c := by
    change -(x - q.center.1) * s + (y - q.center.2) * c = _
    rw [yid]; field_simp [show c ≠ 0 from hc.ne']; ring
  have cc : |c| ≤ 1 := Real.abs_cos_le_one _
  have prod : |t * s * c| ≤ |s| / 2 := by
    rw [abs_mul, abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg s),
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg t) (abs_nonneg s)) cc]
  refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
  · rw [xcoord, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    linarith [abs_add_le (x - q.center.1) (t * s * c)]
  · rw [ycoord, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) cc).trans ht

/-- If one slit covers the projection endpoints with a margin of one
inclination, each contributing fibre contains a full period. This also
handles tiles with both centre phases inside slits. -/
theorem gridTest_mass_of_phase_covered {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200) (q : UnitSquare) (ha : q.inclination ≤ 1 / 100)
    (covered : slitCoversPhase ε q.inclination (q.center.1 - 1 / 2) ∨
      slitCoversPhase ε q.inclination (q.center.2 - 1 / 2)) :
    1 ≤ ∫ z in q.closedTile, gridTest ε p z := by
  let f := gridTest ε p
  obtain ⟨hm, bnd⟩ := gridTest_pointwise he hes hp h₀ h₁
  have px (y : ℝ) : Function.Periodic (fun x => f (x, y)) 1 := by
    intro x
    simp only [f, gridTest, extraSquareTest, retainedWeight, Int.fract_add_one, per x]
  have py (x : ℝ) : Function.Periodic (fun y => f (x, y)) 1 := by
    intro y
    simp only [f, gridTest, extraSquareTest, retainedWeight, Int.fract_add_one, per y]
  have zero (x : ℝ) (h : x ∈ slit ε) (y : ℝ) : f (x, y) = 0 := by
    simp [f, gridTest, extraSquareTest, retainedWeight, not_le.mpr (show Int.fract x < ε from h)]
  have rectMass : (∫ z in rect 1 1, f z) = 1 := by
    have mass := integral_gridTest_grid_tile 1 he hes hp per h₀ h₁ (0,0)
    simpa [rect, integerGrid, gridSquare_closed, f] using mass
  rcases eq_or_lt_of_le q.inclination_nonneg with axis | tilted
  · have raw := gridTest_deficit_le q he (by linarith) hp per h₀ h₁
    rw [← axis] at raw; linarith
  let Q := q.canonical
  let θ := q.signedAngle
  have angle : |θ| = q.inclination := q.abs_signedAngle
  have hs : |Real.sin θ| ≤ q.inclination := Real.abs_sin_le_abs.trans_eq angle
  have sq : θ ^ 2 ≤ q.inclination := by
    have eq : θ ^ 2 = q.inclination ^ 2 := by rw [← angle, sq_abs]
    nlinarith [mul_nonneg q.inclination_nonneg (show 0 ≤ 1 - q.inclination by linarith)]
  have hc : 0 < Real.cos θ := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have width : (1 - Real.cos θ + |Real.sin θ|) / 2 ≤ q.inclination := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  rw [← rectMass]
  rcases covered with h | h
  · simpa only [Q, UnitSquare.closedTile_canonical, f] using
      sign_of_vertical_slit (by linarith : ε < 1) tilted Q hc width h hm
        (fun z => (bnd z).1) (fun z => (bnd z).2.1) px py zero
  · have c' : Real.cos Q.swapAxes.angle = Real.cos θ := Real.cos_neg _
    have s' : |Real.sin Q.swapAxes.angle| = |Real.sin θ| := by
      change |Real.sin (-θ)| = _; rw [Real.sin_neg, abs_neg]
    have y := sign_of_vertical_slit (by linarith : ε < 1) tilted Q.swapAxes (c' ▸ hc)
      (c' ▸ s' ▸ width) h hm (fun z => (bnd z).1) (fun z => (bnd z).2.1) px py zero
    rw [UnitSquare.closedTile_swapAxes, UnitSquare.closedTile_canonical] at y
    have swap : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
      Measure.measurePreserving_swap
    have changeAxes := swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      f q.closedTile
    have symm (z : Point) : f z.swap = f z := by
      dsimp [f, gridTest, extraSquareTest]; ring
    simp_rw [symm] at changeAxes
    exact y.trans_eq changeAxes

end SquarePacking.WastedSpace.GridTile
