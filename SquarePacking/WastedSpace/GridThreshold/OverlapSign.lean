module

public import SquarePacking.WastedSpace.GridThreshold.MaskedSign
public import SquarePacking.WastedSpace.GridThreshold.TileDissection
import Mathlib.MeasureTheory.Function.Floor

/-! # The masked sign when the slits remove little of the overlaps

The unmasked axial gain pays for the exact amount of overlap removed.
This applies even when a slit cuts through an endpoint of the projection.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.GridTile

/-- Reflect across the diagonal if necessary to put the tile at its nonnegative inclination. -/
def positiveTile (q : UnitSquare) : UnitSquare :=
  if 0 ≤ q.signedAngle then q.canonical else q.canonical.swapAxes

theorem positiveTile_angle (q : UnitSquare) : (positiveTile q).angle = q.inclination := by
  rw [← q.abs_signedAngle, positiveTile]
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (lt_of_not_ge (by assumption))).symm

theorem integral_positiveTile (q : UnitSquare) {f : Point → ℝ}
    (symm : ∀ p : Point, f p.swap = f p) :
    (∫ p in (positiveTile q).closedTile, f p) = ∫ p in q.closedTile, f p := by
  unfold positiveTile
  split
  · rw [UnitSquare.closedTile_canonical]
  · rw [UnitSquare.closedTile_swapAxes, UnitSquare.closedTile_canonical]
    have swap : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
      Measure.measurePreserving_swap
    have h := swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      f q.closedTile
    simpa only [symm] using h

/-- The combined physical area removed from the two overlap rectangles.
The slit locations are relative to the actual centre phase. -/
def slitOverlapLoss (ε : ℝ) (q : UnitSquare) : ℝ :=
  let Q := positiveTile q
  let θ := Q.angle
  let a := (Real.cos θ + Real.sin θ - 1) / 2
  let b := (1 - Real.cos θ + Real.sin θ) / 2
  let z := Q.center - ((1 / 2, 1 / 2) : Point)
  let S := (fun p : Point => z + p) ⁻¹' AboveInt.slitSet ε
  volume.real (intrinsicBox θ a b a (1 - b) ∩ S) +
    volume.real (intrinsicBox θ a (1 - b) (-b) (-a) ∩ S)

private abbrev cell : Set Point := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

private theorem slit_meas (ε : ℝ) : MeasurableSet (AboveInt.slitSet ε) :=
  (measurableSet_lt (measurable_fract.comp measurable_fst) measurable_const).union
    (measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const)

private theorem slit_discrepancy_le (q : UnitSquare) (ε : ℝ) {h : Point → ℝ} (mh : Measurable h)
    (pos : ∀ z, 0 ≤ h z) (upper : ∀ z, h z ≤ 2)
    (slit : ∀ z ∈ AboveInt.slitSet ε, h z ≤ 1)
    (per : ∀ (i j : ℤ) (p : Point), h (p.1 + i, p.2 + j) = h p)
    (symm : ∀ p : Point, h p.swap = h p) :
    let g := (AboveInt.slitSet ε).indicator h
    (∫ p in q.closedTile, g p) - (∫ p in cell, g p) ≤ slitOverlapLoss ε q := by
  intro g
  let Q := positiveTile q
  let θ := Q.angle
  let a := (Real.cos θ + Real.sin θ - 1) / 2
  let b := (1 - Real.cos θ + Real.sin θ) / 2
  let z := Q.center - ((1 / 2, 1 / 2) : Point)
  let S := (fun p : Point => z + p) ⁻¹' AboveInt.slitSet ε
  have ms : MeasurableSet S := (slit_meas ε).preimage (measurable_const.add measurable_id)
  have gp (p : Point) : 0 ≤ g p := indicator_nonneg (fun t _ => pos t) _
  have gb (p : Point) : g p ≤ 2 := by
    by_cases hp : p ∈ AboveInt.slitSet ε <;> simp [g, hp, upper]
  have per' (i j : ℤ) (p : Point) : g (p.1 + i, p.2 + j) = g p := by
    have eqn : (p.1 + i, p.2 + j) ∈ AboveInt.slitSet ε ↔ p ∈ AboveInt.slitSet ε := by
      simp [AboveInt.slitSet]
    by_cases hp : p ∈ AboveInt.slitSet ε
    · simp [g, hp, eqn.mpr hp, per]
    · simp [g, hp, mt eqn.mp hp]
  have symm' (p : Point) : g p.swap = g p := by
    have eqn : p.swap ∈ AboveInt.slitSet ε ↔ p ∈ AboveInt.slitSet ε := by
      simp [AboveInt.slitSet, or_comm]
    by_cases hp : p ∈ AboveInt.slitSet ε
    · simp [g, hp, eqn.mpr hp, symm]
    · simp [g, hp, mt eqn.mp hp]
  have th : θ = q.inclination := positiveTile_angle q
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [q.inclination_nonneg, Real.pi_pos], by linarith [q.inclination_le, Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (th ▸ q.inclination_nonneg) (by linarith [q.inclination_le, Real.pi_pos])
  have disc := periodic_tile_dissection_at Q hc hs (mh.indicator (slit_meas ε)) per' gp gb
  rw [← integral_positiveTile q symm', disc]
  have cut (A : Set Point) (fin : volume A ≠ ⊤) :
      (∫ p in A, g (z + p)) ≤ volume.real (A ∩ S) := by
    have eqn (p : Point) : g (z + p) = S.indicator (fun t => h (z + t)) p := by
      by_cases hp : p ∈ S
      · simp only [indicator_of_mem hp, g,
          indicator_of_mem (show z + p ∈ AboveInt.slitSet ε from hp)]
      · simp only [indicator_of_notMem hp, g,
          indicator_of_notMem (show z + p ∉ AboveInt.slitSet ε from hp)]
    simp_rw [eqn]
    rw [setIntegral_indicator ms]
    have f := measure_ne_top_of_subset (inter_subset_left (t := S)) fin
    have ih : IntegrableOn (fun t => h (z + t)) (A ∩ S) := IntegrableOn.of_bound f.lt_top
      ((mh.comp ((measurable_const (a := z)).add measurable_id)).aestronglyMeasurable) 2
      (ae_of_all _ fun u => by simpa [Real.norm_of_nonneg (pos (z + u))] using upper (z + u))
    refine (integral_mono_ae ih (integrableOn_const (C := (1 : ℝ)) f) ?_).trans_eq ?_
    · filter_upwards [ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
        (ae_restrict_mem ms)] with u hu
      exact slit (z + u) hu
    · rw [setIntegral_const, smul_eq_mul, mul_one]
  have x := cut _ (intrinsicBox_finite θ a b a (1 - b))
  have y := cut _ (intrinsicBox_finite θ a (1 - b) (-b) (-a))
  have hole := integral_nonneg (f := fun p => g (z + p))
    (μ := volume.restrict (intrinsicBox θ (-a) a (-a) a))
    (fun p => gp (z + p))
  change _ - _ ≤ volume.real (intrinsicBox θ a b a (1 - b) ∩ S) +
    volume.real (intrinsicBox θ a (1 - b) (-b) (-a) ∩ S)
  linarith only [x, y, hole]

theorem gridTest_cell_mass {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200) {p : ℝ → ℝ}
    (hp : Continuous p) (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    ∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, gridTest ε p z = 1 := by
  change ∫ z in cell, gridTest ε p z = 1
  have eqn : cell =ᵐ[volume] rect 1 1 := Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  rw [setIntegral_congr_set eqn]
  simpa [rect, integerGrid, gridSquare_closed] using
    integral_gridTest_grid_tile 1 he hes hp per h₀ h₁ (0,0)

/-- Bounds on the mean of the unnormalized weight. -/
theorem gridTest_normalizer {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200) {p : ℝ → ℝ}
    (hp : Continuous p) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    0 < (1 - ε) ^ 2 * (1 + 200 * ε * retainedMean ε p) ∧
      (1 - ε) ^ 2 * (1 + 200 * ε * retainedMean ε p) ≤ 1 + 200 * ε := by
  have lt : ε < 1 := by linarith
  have nn (t : ℝ) : 0 ≤ retainedWeight ε t := by
    unfold retainedWeight
    split
    · exact inv_nonneg.mpr (by linarith)
    · exact le_rfl
  have lo : 0 ≤ retainedMean ε p :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (nn t) (h₀ t)
  have hi : retainedMean ε p ≤ 1 := by
    rw [← integral_retainedWeight_one he lt]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_retainedWeight ε _ _).mul_continuousOn hp.continuousOn)
      (intervalIntegrable_retainedWeight ε _ _)
    exact fun t _ => mul_le_of_le_one_right (nn t) (h₁ t)
  have hb : 0 < 1 - ε := by linarith
  have le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_left (by positivity) le).trans
    (by linarith [mul_le_mul_of_nonneg_left hi he])

/-- Keep the raw deficit and the removed overlap area together. On the
slits one axial summand vanishes, so the loss is charged only once. -/
theorem gridTest_deficit_le_slit_loss (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε)
    (hes : ε ≤ 1 / 200) {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) :
    (1 - ε) ^ 2 * (1 + 200 * ε * retainedMean ε p) *
        (1 - ∫ z in q.closedTile, gridTest ε p z) ≤
      (1 - ε) ^ 2 * (1 - ∫ z in q.closedTile, extraSquareTest ε z) +
        100 * ε * slitOverlapLoss ε q - 20 * ε * (1 / Real.cos q.inclination - 1) := by
  let h := fun z : Point => p z.1 + p z.2
  let g := (AboveInt.slitSet ε).indicator h
  let b := 1 - ε
  let N := 1 + 200 * ε * retainedMean ε p
  let R := extraSquareTest ε
  let T := gridTest ε p
  have hb : 0 < b := by dsimp [b]; linarith
  have hμ : 0 ≤ retainedMean ε p := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    apply mul_nonneg _ (h₀ t)
    unfold retainedWeight
    split
    · exact inv_nonneg.mpr hb.le
    · rfl
  have hN : 0 < N := by dsimp [N]; positivity
  have hp₀ (z : Point) : 0 ≤ h z := add_nonneg (h₀ _) (h₀ _)
  have hp₂ (z : Point) : h z ≤ 2 := by dsimp [h]; linarith [h₁ z.1, h₁ z.2]
  have pp (i : ℤ) (t : ℝ) : p (t + i) = p t := by simpa using per.zsmul i t
  have mh : Measurable h :=
    (hp.measurable.comp measurable_fst).add (hp.measurable.comp measurable_snd)
  have hz (x : ℝ) (hx : Int.fract x < ε) : p x = 0 := by
    apply zeroNear ⌊x⌋
    change |Int.fract x| ≤ 3 / 25
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    linarith
  have onSlit (z : Point) (m : z ∈ AboveInt.slitSet ε) : h z ≤ 1 := by
    rcases m with hx | hy
    · simpa [h, hz _ hx] using h₁ z.2
    · simpa [h, hz _ hy] using h₁ z.1
  have pay := slit_discrepancy_le q ε mh hp₀ hp₂ onSlit
    (fun i j z => by simp only [h, pp]) (fun z => add_comm ..)
  change (∫ z in q.closedTile, g z) - (∫ z in cell, g z) ≤ _ at pay
  have rawCell : (∫ z in cell, R z) = 1 := by
    simpa [R, gridTest, retainedMean] using gridTest_cell_mass he hes
      (p := fun _ => (0 : ℝ)) continuous_const (fun _ => rfl) (fun _ => le_rfl)
      (fun _ => zero_le_one)
  have axialCell : (∫ z in cell, h z) = 2 * ∫ t in (0 : ℝ)..1, p t := by
    let I := Ico (0 : ℝ) 1
    have ip : IntegrableOn p I := (hp.continuousOn.integrableOn_compact isCompact_Icc
      ).mono_set Ico_subset_Icc_self
    have ic : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := integrableOn_const (by simp [I])
    have eqn (z : Point) : h z = p z.1 * (1 : ℝ) + 1 * p z.2 := by simp [h]
    simp_rw [eqn]
    change (∫ z in I ×ˢ I, p z.1 * (fun _ : ℝ => (1 : ℝ)) z.2 +
      (fun _ : ℝ => (1 : ℝ)) z.1 * p z.2) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_add (ip.mul_prod ic)
      (ic.mul_prod ip), integral_prod_mul p (fun _ : ℝ => (1 : ℝ)),
      integral_prod_mul (fun _ : ℝ => (1 : ℝ)) p]
    simp [I, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one, two_mul]
  have eqn (z : Point) : (b ^ 2 * N) * T z =
      b ^ 2 * R z + (100 * ε) * (h z - g z) := by
    change (b ^ 2 * N) * (R z * (1 + 100 * ε * h z) / N) = _
    rw [show (b ^ 2 * N) * (R z * (1 + 100 * ε * h z) / N) =
      (b ^ 2 * R z) * (1 + 100 * ε * h z) by field_simp [hN.ne']]
    by_cases hz : z ∈ AboveInt.slitSet ε
    · have hraw : R z = 0 := by
        rcases hz with hx | hy
        · simp [R, extraSquareTest, retainedWeight, not_le.mpr hx]
        · simp [R, extraSquareTest, retainedWeight, not_le.mpr hy]
      simp [g, hz, hraw]
    · have hx : ε ≤ Int.fract z.1 := le_of_not_gt fun h => hz (Or.inl h)
      have hy : ε ≤ Int.fract z.2 := le_of_not_gt fun h => hz (Or.inr h)
      have hraw : b ^ 2 * R z = 1 := by
        simp only [R, extraSquareTest, retainedWeight, hx, hy, ite_true]
        change b ^ 2 * (b⁻¹ * b⁻¹) = 1
        field_simp
      simp [g, hz, hraw]
  have integrate {S : Set Point} (fin : volume S ≠ ⊤) :
      (b ^ 2 * N) * (∫ z in S, T z) = b ^ 2 * (∫ z in S, R z) +
        (100 * ε) * ((∫ z in S, h z) - ∫ z in S, g z) := by
    have mw : Measurable (retainedWeight ε) :=
      measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
    have hR (z : Point) : ‖R z‖ ≤ 4 := by
      have w (t : ℝ) : |retainedWeight ε t| ≤ 2 := by
        unfold retainedWeight
        split
        · rw [abs_of_nonneg (inv_nonneg.mpr hb.le), inv_eq_one_div, div_le_iff₀ hb]
          dsimp [b] at *; linarith only [hes]
        · norm_num
      rw [Real.norm_eq_abs, show R z = retainedWeight ε z.1 * retainedWeight ε z.2 from rfl,
        abs_mul]
      exact (mul_le_mul (w _) (w _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have iR : IntegrableOn R S := IntegrableOn.of_bound fin.lt_top ((mw.comp measurable_fst).mul
      (mw.comp measurable_snd)).aestronglyMeasurable 4 (ae_of_all _ hR)
    have ih := IntegrableOn.of_bound fin.lt_top mh.aestronglyMeasurable 2
      (ae_of_all _ fun z => by simpa [Real.norm_of_nonneg (hp₀ z)] using hp₂ z)
    have ig : IntegrableOn g S := ih.indicator (slit_meas ε)
    rw [← integral_const_mul, integral_congr_ae (ae_of_all _ eqn),
      integral_add (f := fun z => b ^ 2 * R z) (g := fun z => (100 * ε) * (h z - g z))
        (iR.const_mul _) ((ih.sub ig).const_mul _), integral_const_mul, integral_const_mul,
      integral_sub (f := h) (g := g) ih ig]
  have cellFin : volume cell ≠ ⊤ := by simp [cell, Measure.volume_eq_prod, Measure.prod_prod]
  have tile := integrate (S := q.closedTile) (by simp)
  have cellId := integrate cellFin
  rw [gridTest_cell_mass he hes hp per h₀ h₁, rawCell, axialCell] at cellId
  have ax := axial_secant_near_grid_line q hp per h₁ zeroNear hmean small near
  change _ ≤ (∫ z in q.closedTile, h z) - _ at ax
  change b ^ 2 * N * (1 - ∫ z in q.closedTile, T z) ≤
    b ^ 2 * (1 - ∫ z in q.closedTile, R z) + _ - _
  linarith only [tile,cellId,mul_le_mul_of_nonneg_left ax he,mul_le_mul_of_nonneg_left pay he]

/-- The almost-full-retention case of the masked sign. The threshold measures
actual area, so it covers all orientations and both endpoints of either slit. -/
theorem gridTest_margin_of_small_overlap_loss (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε)
    (hes : ε ≤ 1 / 200) {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) (loss : slitOverlapLoss ε q ≤ q.inclination ^ 2 / 80)
    {gain : ℝ} (budget : (1 + 200 * ε * retainedMean ε p) * gain ≤
      6 / 5 * ε * q.inclination ^ 2) :
    1 + gain ≤ ∫ z in q.closedTile, gridTest ε p z := by
  have raw := (le_div_iff₀ (sq_pos_of_pos (show 0 < 1 - ε by linarith))).mp
    (AboveInt.one_sub_integral_extraSquareTest_le q he (by linarith))
  have sec := sq_div_two_le_secant_sub_one (θ := q.inclination)
    (by rw [abs_of_nonneg q.inclination_nonneg]; linarith)
  have J := (gridTest_normalizer he hes hp h₀ h₁).1
  have comp := gridTest_deficit_le_slit_loss q he hes hp per h₀ h₁ zeroNear hmean small near
  have hb : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  apply le_of_mul_le_mul_left _ J
  linarith only [raw,comp,mul_le_mul_of_nonneg_left sec he,mul_le_mul_of_nonneg_left loss he,
    mul_le_mul_of_nonneg_left budget (sq_nonneg (1 - ε)),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ ε * q.inclination ^ 2 by positivity),
    mul_nonneg he (sq_nonneg q.inclination)]

/-- The zero-margin consequence used by the unrestricted grid obstruction. -/
theorem gridTest_mass_near_of_small_overlap_loss (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε)
    (hes : ε ≤ 1 / 200) {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) (loss : slitOverlapLoss ε q ≤ q.inclination ^ 2 / 80) :
    1 ≤ ∫ z in q.closedTile, gridTest ε p z := by
  simpa using gridTest_margin_of_small_overlap_loss q he hes hp per h₀ h₁ zeroNear
    hmean small near loss (gain := 0) (by rw [mul_zero]; positivity)

end SquarePacking.WastedSpace.GridTile
