module

public import AboveInt.CoarseAboveInteger
public import SquarePacking.WastedSpace.AboveInteger
public import SquarePacking.WastedSpace.GridThreshold.PeriodicTile
import Mathlib.MeasureTheory.Function.Floor

/-! # The two-coordinate weight for extra tiles

The factor `extraSquareTest` includes the normalization of the unperturbed
slits. Thus the remaining normalizer in Section 1 of *One more square above
a grid* is `1 + 200 ε μ`, where `μ` is the retained mean of the axial weight.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace

def retainedMean (ε : ℝ) (p : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, retainedWeight ε t * p t

def gridTest (ε : ℝ) (p : ℝ → ℝ) (z : Point) : ℝ :=
  extraSquareTest ε z * (1 + 100 * ε * (p z.1 + p z.2)) / (1 + 200 * ε * retainedMean ε p)

private theorem weight_nonneg {ε : ℝ} (hε : ε < 1) (t : ℝ) : 0 ≤ retainedWeight ε t := by
  unfold retainedWeight
  split
  · exact inv_nonneg.mpr (sub_nonneg.mpr hε.le)
  · exact le_rfl

private theorem retainedMean_nonneg {ε : ℝ} (hε : ε < 1) {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ p t) :
    0 ≤ retainedMean ε p :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (weight_nonneg hε t) (hp t)

/-- The normalized test has mass exactly `k²` on the enlarged board. -/
theorem integral_gridTest (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) {p : ℝ → ℝ}
    (hp : Continuous p) (per : Function.Periodic p 1) (hp₀ : ∀ t, 0 ≤ p t) :
    ∫ z in rect (k + ε) (k + ε), gridTest ε p z = (k : ℝ) ^ 2 := by
  let I := Icc 0 ((k : ℝ) + ε)
  let w := retainedWeight ε
  let v := fun t => w t * p t
  have hside : 0 ≤ (k : ℝ) + ε := by positivity
  have hiw : IntegrableOn w I := (intervalIntegrable_iff_integrableOn_Icc_of_le hside).mp
    (intervalIntegrable_retainedWeight ε _ _)
  have hiv : IntegrableOn v I := (intervalIntegrable_iff_integrableOn_Icc_of_le hside).mp
    ((intervalIntegrable_retainedWeight ε _ _).mul_continuousOn hp.continuousOn)
  have mw : ∫ t in I, w t = k := by
    simpa only [I, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hside]
      using integral_retainedWeight k hε hε'
  have mv : ∫ t in I, v t = k * retainedMean ε p := by
    simpa only [I, v, w, retainedMean, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hside]
      using integral_retainedWeight_mul_periodic hp per k hε hε'
  let H := fun z : Point => w z.1 * w z.2 + 100 * ε * (v z.1 * w z.2 + w z.1 * v z.2)
  have heq (z : Point) : gridTest ε p z = H z / (1 + 200 * ε * retainedMean ε p) := by
    dsimp [gridTest, extraSquareTest, H, v, w]
    ring
  simp_rw [heq]
  rw [integral_div]
  change (∫ z in I ×ˢ I, H z) / _ = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  dsimp only [H]
  have hi : Integrable (fun z : Point => v z.1 * w z.2 + w z.1 * v z.2)
      ((volume.restrict I).prod (volume.restrict I)) :=
    (hiv.mul_prod hiw).add (hiw.mul_prod hiv)
  rw [integral_add (hiw.mul_prod hiw) (hi.const_mul (100 * ε)),
    integral_const_mul, integral_add (hiv.mul_prod hiw) (hiw.mul_prod hiv), integral_prod_mul,
    integral_prod_mul, integral_prod_mul, mw, mv]
  have hm := retainedMean_nonneg hε' hp₀
  apply (div_eq_iff (by positivity : 1 + 200 * ε * retainedMean ε p ≠ 0)).mpr
  ring

private theorem integrableOn_gridTest {a b ε : ℝ} (ha : 0 ≤ a) (hε : ε < 1)
    {p : ℝ → ℝ} (hp : Continuous p) : IntegrableOn (gridTest ε p) (rect a b) := by
  have h := AboveInt.integrableOn_extraSquareTest_rect (b := b) ha hε
  have hc : Continuous (fun z : Point => 1 + 100 * ε * (p z.1 + p z.2)) := by fun_prop
  exact (h.mul_continuousOn hc.continuousOn (isCompact_Icc.prod isCompact_Icc)).div_const _

/-- Integration on the board splits into the uncovered region and the closed
tiles. The closed tiles may share edges of measure zero. -/
theorem integral_uncovered_eq_sub_tiles {ι : Type*} [Fintype ι] {a b : ℝ}
    (P : Packing ι a b) {f : Point → ℝ} (hf : IntegrableOn f (rect a b)) :
    (∫ z in P.uncovered, f z) = (∫ z in rect a b, f z) -
      ∑ i, ∫ z in (P.tile i).closedTile, f z := by
  have hsub := iUnion_subset P.contained
  have hmeas (i) := (P.tile i).isClosed_closedTile.measurableSet
  have hae (q : UnitSquare) : q.closedTile ≤ᵐ[volume] q.openTile :=
    q.closedTile_ae_eq_openTile.mono fun _ h => h.mp
  have hsum := integral_iUnion_ae (fun i => (hmeas i).nullMeasurableSet)
    (fun i j hij => (P.disjoint hij).aedisjoint.mono_ae (hae (P.tile i)) (hae (P.tile j)))
    (hf.mono_set hsub)
  rw [Packing.uncovered, setIntegral_sdiff (MeasurableSet.iUnion hmeas) hf hsub,
    hsum, tsum_fintype]

/-- The deficit summed over the actual tiles pays for the extra count and
the entire mass of the uncovered set. Tile boundaries have zero area. -/
theorem gridTest_balance {k m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) {p : ℝ → ℝ}
    (hp : Continuous p) (per : Function.Periodic p 1) (hp₀ : ∀ t, 0 ≤ p t)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε)) :
    (m : ℝ) + ∫ z in P.uncovered, gridTest ε p z =
      ∑ i, (1 - ∫ z in (P.tile i).closedTile, gridTest ε p z) := by
  have hai := integrableOn_gridTest (b := (k : ℝ) + ε) (by positivity : 0 ≤ (k : ℝ) + ε) hε' hp
  rw [integral_uncovered_eq_sub_tiles P hai, integral_gridTest k hε hε' hp per hp₀,
    Finset.sum_sub_distrib]
  simp
  ring

/-- For small slits the test pays at least half the off-slit waste, uniformly
in the choice of the nonnegative axial function bounded by one. -/
theorem extra_add_half_nonSlitWaste_le_gridTest_deficit {k m : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 200) {p : ℝ → ℝ}
    (hp : Continuous p) (per : Function.Periodic p 1) (hp₀ : ∀ t, 0 ≤ p t) (hp₁ : ∀ t, p t ≤ 1)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε)) :
    (m : ℝ) + AboveInt.nonSlitWaste P ε / 2 ≤
      ∑ i, (1 - ∫ z in (P.tile i).closedTile, gridTest ε p z) := by
  have he : ε < 1 := by linarith
  have hside : 0 ≤ (k : ℝ) + ε := by positivity
  have hmean : retainedMean ε p ≤ 1 := by
    rw [← integral_retainedWeight_one hε he]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_retainedWeight ε _ _).mul_continuousOn hp.continuousOn)
      (intervalIntegrable_retainedWeight ε _ _) fun t _ =>
        mul_le_of_le_one_right (weight_nonneg he t) (hp₁ t)
  have hden : 0 < 1 + 200 * ε * retainedMean ε p := by
    have := retainedMean_nonneg he hp₀
    positivity
  have hden' : 1 + 200 * ε * retainedMean ε p ≤ 2 := by
    nlinarith only [hsmall, mul_le_mul_of_nonneg_left hmean hε]
  have hpoint (z : Point) : extraSquareTest ε z / 2 ≤ gridTest ε p z := by
    rw [gridTest, le_div_iff₀ hden]
    have hw := AboveInt.extraSquareTest_nonneg he z
    have hgain := mul_nonneg hw (mul_nonneg (by positivity : 0 ≤ 100 * ε)
      (add_nonneg (hp₀ z.1) (hp₀ z.2)))
    nlinarith only [hgain, mul_le_mul_of_nonneg_left hden' hw]
  rw [← gridTest_balance hε he hp per hp₀ P]
  apply add_le_add_right
  calc
    _ ≤ (∫ z in P.uncovered, extraSquareTest ε z) / 2 :=
      div_le_div_of_nonneg_right (AboveInt.nonSlitWaste_le_integral_uncovered hside hε he P)
        (by norm_num)
    _ = ∫ z in P.uncovered, extraSquareTest ε z / 2 := (integral_div ..).symm
    _ ≤ _ := integral_mono
      (((AboveInt.integrableOn_extraSquareTest_rect hside he).mono_set sdiff_subset).div_const 2)
      ((integrableOn_gridTest hside he hp).mono_set sdiff_subset) hpoint

/-- Cost of perturbing the raw signed deficit, before division by the positive normalizer. -/
theorem gridTest_deficit_comparison (q : UnitSquare) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (hp₀ : ∀ t, 0 ≤ p t) (hp₁ : ∀ t, p t ≤ 1) :
    (1 + 200 * ε * retainedMean ε p) * (1 - ∫ z in q.closedTile, gridTest ε p z) ≤
      (1 - ∫ z in q.closedTile, extraSquareTest ε z) + 800 * ε * q.inclination ^ 2 := by
  let w := retainedWeight ε
  let v := fun t => w t * p t
  let g := fun z : Point => extraSquareTest ε z * (p z.1 + p z.2)
  have he : ε < 1 := by linarith
  have mw : Measurable w :=
    measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
  have mold : Measurable (extraSquareTest ε) :=
    (mw.comp measurable_fst).mul (mw.comp measurable_snd)
  have mg : Measurable g := mold.mul ((hp.measurable.comp measurable_fst).add
    (hp.measurable.comp measurable_snd))
  have wle (t : ℝ) : w t ≤ 2 := by
    dsimp [w, retainedWeight]
    split
    · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    · norm_num
  have hraw (z : Point) : extraSquareTest ε z ≤ 4 := by
    change w z.1 * w z.2 ≤ 4
    exact (mul_le_mul (wle z.1) (wle z.2) (weight_nonneg he _) (by norm_num)).trans (by norm_num)
  have h₀ (z : Point) : 0 ≤ g z :=
    mul_nonneg (AboveInt.extraSquareTest_nonneg he _) (add_nonneg (hp₀ _) (hp₀ _))
  have h₁ (z : Point) : g z ≤ 8 := by
    have hs : p z.1 + p z.2 ≤ 2 := by linarith [hp₁ z.1, hp₁ z.2]
    exact (mul_le_mul (hraw z) hs (add_nonneg (hp₀ _) (hp₀ _)) (by norm_num)).trans (by norm_num)
  have pshift (t : ℝ) (i : ℤ) : p (t + i) = p t := by
    simpa using (per.zsmul i t)
  have gap := GridTile.periodic_tile_deficit_le q (f := g) (M := 8) (fun i j z => by
    simp only [g, extraSquareTest, retainedWeight, Int.fract_add_intCast, pshift]) mg h₀ h₁
  let I := Ico (0 : ℝ) 1
  have iw : IntegrableOn w I := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (intervalIntegrable_retainedWeight ε _ _) |>.mono_set Ico_subset_Icc_self
  have iv : IntegrableOn v I := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    ((intervalIntegrable_retainedWeight ε _ _).mul_continuousOn hp.continuousOn) |>.mono_set
      Ico_subset_Icc_self
  have mgcell : (∫ z in I ×ˢ I, g z) = 2 * retainedMean ε p := by
    have eqg (z : Point) : g z = v z.1 * w z.2 + w z.1 * v z.2 := by
      dsimp [g, v, w, extraSquareTest]; ring
    simp_rw [eqg]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_add (iv.mul_prod iw) (iw.mul_prod iv),
      integral_prod_mul, integral_prod_mul]
    have hw : (∫ t in I, w t) = 1 := by
      simpa [I, w, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        using integral_retainedWeight_one hε he
    have hv : (∫ t in I, v t) = retainedMean ε p := by
      rw [retainedMean, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
    rw [hw, hv]; ring
  rw [mgcell] at gap
  have intOld : IntegrableOn (extraSquareTest ε) q.closedTile :=
    IntegrableOn.of_bound (by simp) mold.aestronglyMeasurable 4 (ae_of_all _ fun z => by
      simpa [Real.norm_of_nonneg (AboveInt.extraSquareTest_nonneg he z)] using hraw z)
  have intG : IntegrableOn g q.closedTile :=
    IntegrableOn.of_bound (by simp) mg.aestronglyMeasurable 8 (ae_of_all _ fun z => by
      simpa [Real.norm_of_nonneg (h₀ z)] using h₁ z)
  let d := 1 + 200 * ε * retainedMean ε p
  have hd : 0 ≤ d - 1 := by
    dsimp [d]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hε)
      (retainedMean_nonneg he hp₀)]
  have eqH (z : Point) : gridTest ε p z = (extraSquareTest ε z + 100 * ε * g z) / d := by
    dsimp [gridTest, g, d]; ring
  simp_rw [eqH]
  rw [integral_div, integral_add intOld (intG.const_mul _), integral_const_mul]
  change d * (1 - _ / d) ≤ _
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (by linarith : d ≠ 0)]
  have scaled := mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ 100 * ε)
  dsimp only [d]
  nlinarith only [scaled]

/-- The uniform signed estimate of Section 1 for the actual slit-masked,
normalized weight, at every tile placement and inclination. -/
theorem gridTest_deficit_le (q : UnitSquare) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (hp₀ : ∀ t, 0 ≤ p t) (hp₁ : ∀ t, p t ≤ 1) :
    1 - (∫ z in q.closedTile, gridTest ε p z) ≤ 808 * ε * q.inclination ^ 2 := by
  have comp := gridTest_deficit_comparison q hε hsmall hp per hp₀ hp₁
  have old := AboveInt.one_sub_integral_extraSquareTest_le_sq q hε hsmall
  let d := 1 + 200 * ε * retainedMean ε p
  have hd : 1 ≤ d := by
    dsimp [d]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (retainedMean_nonneg (by linarith : ε < 1) hp₀))
  apply le_of_mul_le_mul_left (a := d) _ (zero_lt_one.trans_le hd)
  have scale := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 808 * ε * q.inclination ^ 2)
  change d * _ ≤ _ at comp
  linarith only [comp, old, scale]

/-- Bounds needed when replacing tile weights by unit-cell constants. The
test is nonnegative, detects uncovered points outside the slits, and is
within `800 ε` of Daniel's test at every point. -/
theorem gridTest_pointwise {ε : ℝ} (he : 0 ≤ ε) (ht : ε ≤ 1 / 200) {p : ℝ → ℝ}
    (hp : Continuous p) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    Measurable (gridTest ε p) ∧ ∀ z, 0 ≤ gridTest ε p z ∧ gridTest ε p z ≤ 8 ∧
      (z ∉ AboveInt.slitSet ε → 1 / 2 ≤ gridTest ε p z) ∧
      |gridTest ε p z - extraSquareTest ε z| ≤ 800 * ε := by
  have he' : ε < 1 := by linarith
  have mw : Measurable (retainedWeight ε) :=
    measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
  have m : Measurable (extraSquareTest ε) := (mw.comp measurable_fst).mul (mw.comp measurable_snd)
  have mm := retainedMean_nonneg he' h₀
  have mm' : retainedMean ε p ≤ 1 := by
    rw [← integral_retainedWeight_one he he']
    exact intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_retainedWeight ε _ _).mul_continuousOn hp.continuousOn)
      (intervalIntegrable_retainedWeight ε _ _) fun t _ =>
        mul_le_of_le_one_right (weight_nonneg he' t) (h₁ t)
  let d := 1 + 200 * ε * retainedMean ε p
  have hd : 1 ≤ d := le_add_of_nonneg_right (mul_nonneg (by positivity) mm)
  have hd₀ := zero_lt_one.trans_le hd
  have hd' : d ≤ 2 := by
    dsimp [d]; nlinarith only [ht, mul_le_mul_of_nonneg_left mm' he]
  refine ⟨?_, fun z => ?_⟩
  · unfold gridTest
    exact (m.mul (measurable_const.add (measurable_const.mul
      ((hp.measurable.comp measurable_fst).add (hp.measurable.comp measurable_snd))))).div_const _
  let h := p z.1 + p z.2
  have hn : 0 ≤ h := add_nonneg (h₀ _) (h₀ _)
  have hle : h ≤ 2 := by dsimp [h]; linarith [h₁ z.1, h₁ z.2]
  have ho := AboveInt.extraSquareTest_nonneg he' z
  have wle (t : ℝ) : retainedWeight ε t ≤ 2 := by
    unfold retainedWeight
    split
    · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    · norm_num
  have hb : extraSquareTest ε z ≤ 4 :=
    (mul_le_mul (wle _) (wle _) (weight_nonneg he' _) (by norm_num)).trans (by norm_num)
  change 0 ≤ extraSquareTest ε z * (1 + 100 * ε * h) / d ∧ _
  have hdif : gridTest ε p z - extraSquareTest ε z =
      (extraSquareTest ε z * (100 * ε) * (h - 2 * retainedMean ε p)) / d := by
    change _ / d - _ = _
    field_simp [hd₀.ne']
    dsimp [d, h]; ring
  have gap : |gridTest ε p z - extraSquareTest ε z| ≤ 800 * ε := by
    rw [hdif, abs_div, abs_of_pos hd₀]
    apply (div_le_self (abs_nonneg _) hd).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ho, abs_of_nonneg (by positivity : 0 ≤ 100 * ε)]
    have hh : |h - 2 * retainedMean ε p| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ (4 * (100 * ε)) * 2 := by gcongr
      _ = _ := by ring
  refine ⟨by positivity, by linarith [(abs_le.mp gap).2], fun hz => ?_, gap⟩
  change 1 / 2 ≤ _ / d
  rw [le_div_iff₀ hd₀]
  have hw := AboveInt.one_le_extraSquareTest_of_notMem_slitSet he he' hz
  have hmul := mul_nonneg ho (mul_nonneg (by positivity : 0 ≤ 100 * ε) hn)
  dsimp [h] at hmul
  linarith only [hw, hd', hmul]

/-- The absolute cell error in Section 2 is at most `824 ε`; the same
estimate holds on every rotated unit tile. -/
theorem integral_abs_gridTest_tile (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε) (ht : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    (∫ z in q.closedTile, |1 - gridTest ε p z|) ≤ 824 * ε := by
  obtain ⟨hm, h⟩ := gridTest_pointwise he ht hp h₀ h₁
  have newInt : IntegrableOn (gridTest ε p) q.closedTile :=
    IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable 8 (ae_of_all _ fun z => by
      simpa [Real.norm_of_nonneg (h z).1] using (h z).2.1)
  have mw : Measurable (retainedWeight ε) :=
    measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
  have mold : Measurable (extraSquareTest ε) :=
    (mw.comp measurable_fst).mul (mw.comp measurable_snd)
  have oldInt : IntegrableOn (extraSquareTest ε) q.closedTile :=
    IntegrableOn.of_bound (by simp) mold.aestronglyMeasurable (8 + 800 * ε) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (AboveInt.extraSquareTest_nonneg (by linarith) z)]
      linarith [(h z).2.1, (abs_le.mp (h z).2.2.2).1])
  have ci : IntegrableOn (fun _ : Point => (1 : ℝ)) q.closedTile := integrableOn_const (by simp)
  have cε : IntegrableOn (fun _ : Point => 800 * ε) q.closedTile := integrableOn_const (by simp)
  have b := integral_mono ((ci.sub newInt).abs) (((ci.sub oldInt).abs).add cε)
    (fun z => (abs_sub_le (1 : ℝ) (extraSquareTest ε z) (gridTest ε p z)).trans
      (add_le_add le_rfl (by rw [abs_sub_comm]; exact (h z).2.2.2)))
  simp only [Pi.add_apply, Pi.sub_apply] at b
  rw [integral_add (f := fun z => |1 - extraSquareTest ε z|) (ci.sub oldInt).abs cε,
    setIntegral_const, measureReal_def,
    q.volume_closedTile, ENNReal.toReal_one, one_smul] at b
  linarith only [b, integral_abs_extraSquareTest_tile q he (by linarith : ε ≤ 1 / 2)]

/-- Each cell in an integer square grid has mass exactly one. -/
theorem integral_gridTest_grid_tile (k : ℕ) {ε : ℝ} (he : 0 ≤ ε) (ht : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t)
    (h₁ : ∀ t, p t ≤ 1) (i : Fin k × Fin k) :
    ∫ z in ((integerGrid k k).tile i).closedTile, gridTest ε p z = 1 := by
  let G := (integerGrid k k).enlarge (le_add_of_nonneg_right he) (le_add_of_nonneg_right he)
  have small : ε < 1 := by linarith
  have b := integral_uncovered_eq_sub_tiles G
    (integrableOn_gridTest (by positivity) small hp)
  rw [integral_gridTest k he small hp per h₀] at b
  have hn := integral_nonneg (f := gridTest ε p) (μ := volume.restrict G.uncovered)
    (fun z : Point => ((gridTest_pointwise he ht hp h₀ h₁).2 z).1)
  let error (i : Fin k × Fin k) := (∫ z in (G.tile i).closedTile, gridTest ε p z) - 1
  have hpos (i) : 0 ≤ error i := by
    have h := gridTest_deficit_le (G.tile i) he (by linarith) hp per h₀ h₁
    have hθ : (G.tile i).inclination = 0 := gridSquare_inclination _
    simp [hθ] at h
    exact sub_nonneg.mpr (by linarith)
  have hsum : (∑ i, error i) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg (fun i _ => hpos i))
    simp only [error, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one]
    linarith
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hsum i
    (Finset.mem_univ _))

end SquarePacking.WastedSpace
