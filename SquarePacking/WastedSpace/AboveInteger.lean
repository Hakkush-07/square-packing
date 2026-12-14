module

public import SquarePacking.Deficiency.Basic
public import SquarePacking.Geometry.LocalWaste
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # A periodic test for adding squares to an integer grid

Deleting the first ε of each coordinate period and renormalizing gives a
nonnegative test whose integral on a square of side k + ε is exactly k².
Its absolute discrepancy on every rotated unit tile is O(ε).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace

/-- One-dimensional factor of the periodic test. -/
def retainedWeight (ε t : ℝ) : ℝ :=
  if ε ≤ Int.fract t then (1 - ε)⁻¹ else 0

/-- The product test for extra unit squares. -/
def extraSquareTest (ε : ℝ) (p : Point) : ℝ := retainedWeight ε p.1 * retainedWeight ε p.2

private theorem periodic_weight (ε : ℝ) : Function.Periodic (retainedWeight ε) 1 :=
  fun t => by simp [retainedWeight, Int.fract_add_one]

theorem intervalIntegrable_retainedWeight (ε a b : ℝ) :
    IntervalIntegrable (retainedWeight ε) volume a b := by
  rw [intervalIntegrable_iff]
  let S : Set ℝ := {t | ε ≤ Int.fract t}
  have hm : MeasurableSet S := measurableSet_le measurable_const measurable_fract
  exact (integrableOn_const (s := Set.uIoc a b) (C := (1 - ε)⁻¹) measure_Ioc_lt_top.ne).indicator hm

private theorem interval_eq_const {f : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ico a b, f t = v) : ∫ t in a..b, f t = (b - a) * v := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico h, setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem weight_on_period {ε t : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) :
    (t ∈ Ico 0 ε → retainedWeight ε t = 0) ∧
      (t ∈ Ico ε 1 → retainedWeight ε t = (1 - ε)⁻¹) := by
  constructor <;> rintro ⟨hl, hu⟩
  · simp [retainedWeight, Int.fract_eq_self.mpr ⟨hl, hu.trans hε'⟩, hu.not_ge]
  · simp [retainedWeight, Int.fract_eq_self.mpr ⟨hε.trans hl, hu⟩, hl]

theorem integral_retainedWeight_one {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) :
    ∫ t in (0 : ℝ)..1, retainedWeight ε t = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_retainedWeight ε 0 ε)
    (intervalIntegrable_retainedWeight ε ε 1),
    interval_eq_const hε (fun t => (weight_on_period hε hε').1),
    interval_eq_const hε'.le (fun t => (weight_on_period hε hε').2)]
  field_simp; ring

/-- Exact cancellation of the excess length in each coordinate. -/
theorem integral_retainedWeight (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) :
    ∫ t in (0 : ℝ)..(k + ε), retainedWeight ε t = k := by
  have he := interval_eq_const hε (fun t => (weight_on_period hε hε').1)
  have h := (periodic_weight ε).intervalIntegral_add_zsmul_eq (k : ℤ) ε
    (intervalIntegrable_retainedWeight ε)
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_retainedWeight ε 0 ε)
    (intervalIntegrable_retainedWeight ε ε (k + ε)), add_comm (k : ℝ) ε, h, he,
    (periodic_weight ε).intervalIntegral_add_eq ε 0, zero_add, integral_retainedWeight_one hε hε']
  ring

/-- The integral on the full container is exactly the number of grid cells. -/
theorem integral_extraSquareTest (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) :
    ∫ p in rect (k + ε) (k + ε), extraSquareTest ε p = (k : ℝ) ^ 2 := by
  unfold extraSquareTest rect
  rw [Measure.volume_eq_prod, setIntegral_prod_mul,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ (k : ℝ) + ε),
    integral_retainedWeight k hε hε', pow_two]

private theorem integral_abs_period {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (a : ℝ) :
    ∫ t in a..(a + 2), |1 - retainedWeight ε t| = 4 * ε := by
  let f (t : ℝ) := |1 - retainedWeight ε t|
  have per : Function.Periodic f 1 := fun t => by dsimp [f]; rw [(periodic_weight ε) t]
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const.sub (intervalIntegrable_retainedWeight ε a b)).abs
  have hp : 0 < 1 - ε := sub_pos.mpr hε'
  have h : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ hp).mpr (by linarith)
  have h₁ : ∫ t in (0 : ℝ)..1, f t = 2 * ε := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε 1),
      interval_eq_const hε (v := 1) (fun t ht => by simp [f, (weight_on_period hε hε').1 ht]),
      interval_eq_const hε'.le (v := (1 - ε)⁻¹ - 1) (fun t ht => by
        dsimp [f]
        rw [(weight_on_period hε hε').2 ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)])]
    field_simp; ring
  have h₂ := per.intervalIntegral_add_zsmul_eq (2 : ℤ) a hi
  rw [per.intervalIntegral_add_eq a 0, zero_add, h₁] at h₂
  simpa [f, zsmul_eq_mul, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h₂

/-- Signed cancellation depends on inclination. The absolute error is bounded
uniformly, even for a square at forty-five degrees. -/
theorem integral_abs_extraSquareTest_tile (q : UnitSquare) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) :
    ∫ p in q.closedTile, |1 - extraSquareTest ε p| ≤ 24 * ε := by
  let I (c : ℝ) := Icc (c - 1) (c + 1)
  let B := I q.center.1 ×ˢ I q.center.2
  let f (t : ℝ) := |1 - retainedWeight ε t|
  let g (p : Point) := f p.1 * 1 + 2 * f p.2
  have short : ε < 1 := by linarith
  have hi (c : ℝ) : IntegrableOn f (I c) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : c - 1 ≤ c + 1)).mp
    exact (intervalIntegrable_const.sub (intervalIntegrable_retainedWeight ε _ _)).abs
  have int (c : ℝ) : ∫ t in I c, f t = 4 * ε := by
    rw [show I c = Icc (c - 1) ((c - 1) + 2) by dsimp [I]; congr 1; ring,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact integral_abs_period hε short _
  have hiB : IntegrableOn g B := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((hi _).mul_prod (integrableOn_const measure_Icc_lt_top.ne)).add
      ((integrableOn_const measure_Icc_lt_top.ne).mul_prod (hi _))
  have sub : q.closedTile ⊆ B := by
    intro p hp
    let z := Complex.measurableEquivRealProd.symm p - Complex.measurableEquivRealProd.symm q.center
    have hz := q.closedTile_subset_disk hp
    change dist (Complex.measurableEquivRealProd.symm p)
      (Complex.measurableEquivRealProd.symm q.center) < 1 at hz
    rw [dist_eq_norm] at hz
    have hx : |p.1 - q.center.1| < 1 := (Complex.abs_re_le_norm z).trans_lt hz
    have hy : |p.2 - q.center.2| < 1 := (Complex.abs_im_le_norm z).trans_lt hz
    exact ⟨⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩,
      ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩⟩
  have bound (p : Point) : |1 - extraSquareTest ε p| ≤ g p := by
    let u := retainedWeight ε p.1
    let v := retainedWeight ε p.2
    have h : |u| ≤ 2 := by
      dsimp [u, retainedWeight]; split
      · rw [abs_of_nonneg (by positivity : 0 ≤ (1 - ε)⁻¹), inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      · norm_num
    change |1 - u * v| ≤ |1 - u| * 1 + 2 * |1 - v|
    rw [show 1 - u * v = (1 - u) + u * (1 - v) by ring, mul_one]
    exact (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
  have len (c : ℝ) : volume.real (I c) = 2 := by
    rw [measureReal_def, Real.volume_Icc, show c + 1 - (c - 1) = 2 by ring]; norm_num
  calc
    _ ≤ ∫ p in q.closedTile, g p := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hiB.mono_set sub) (ae_of_all _ bound)
    _ ≤ ∫ p in B, g p := setIntegral_mono_set hiB (ae_of_all _ fun p =>
      add_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) (mul_nonneg (by norm_num) (abs_nonneg _)))
      (ae_of_all _ sub)
    _ = _ := by
      change (∫ p in I _ ×ˢ I _, f p.1 * 1 + 2 * f p.2) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_add
        ((hi _).mul_prod (integrableOn_const measure_Icc_lt_top.ne))
        ((integrableOn_const measure_Icc_lt_top.ne).mul_prod (hi _)),
        integral_prod_mul f (fun _ => (1 : ℝ)), integral_prod_mul (fun _ => (2 : ℝ)) f,
        int, int, setIntegral_const, setIntegral_const, len, len, smul_eq_mul, smul_eq_mul]
      ring

/-- The grid at the next integer side accommodates up to `k` extra tiles. -/
theorem minimumSide_extra_le_one {k m : ℕ} (hm : m ≤ k) :
    minimumSide (k ^ 2 + m) ≤ (k : ℝ) + 1 := by
  have hn : k ^ 2 + m ≤ (k + 1) ^ 2 := by nlinarith
  simpa using (minimumSide_mono hn).trans_eq (minimumSide_sq (k + 1))

/-- Area forces a side increment of at least `m/(3k)`. -/
theorem extra_count_le_side_increment {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) :
    (m : ℝ) ≤ 3 * k * (minimumSide (k ^ 2 + m) - k) := by
  let s := minimumSide (k ^ 2 + m)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k : ℝ) ≤ s := (minimumSide_sq k) ▸ minimumSide_mono (Nat.le_add_right (k ^ 2) m)
  have hs' : s ≤ k + 1 := minimumSide_extra_le_one hm
  obtain ⟨hs₀, ⟨P⟩⟩ := minimumSide_attained (k ^ 2 + m)
  have harea : (k : ℝ) ^ 2 + m ≤ s * s := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_pow] using P.card_le_area hs₀ hs₀
  change _ ≤ 3 * k * (s - k)
  nlinarith only [harea, mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2 * (k : ℝ) - s by linarith)]

/-- In the range `k^(3/5) ≤ m ≤ k`, area alone gives the proposed extra-square
lower bound with constant one third. -/
theorem minimumSide_extra_of_many_additions {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    (hmany : (k : ℝ) ^ (3 / 5 : ℝ) ≤ m) :
    (1 / 3 : ℝ) * (m : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) ^ (-(5 / 8) : ℝ) ≤
      minimumSide (k ^ 2 + m) - k := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos := zero_lt_one.trans_le hk₁
  have hmpos : 0 < (m : ℝ) := (Real.rpow_pos_of_pos hkpos _).trans_le hmany
  have hcount := extra_count_le_side_increment hk hm
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hkpos.le _) hmany (by norm_num : (0 : ℝ) ≤ 5 / 8)
  rw [← Real.rpow_mul hkpos.le, show (3 / 5 : ℝ) * (5 / 8) = 3 / 8 by norm_num] at hr
  have hpower : (m : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ) ≤ m := calc
    _ ≤ (m : ℝ) ^ (3 / 8 : ℝ) * (m : ℝ) ^ (5 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by rw [← Real.rpow_add hmpos, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one]
  have he : (k : ℝ) ^ (-(5 / 8) : ℝ) * k = (k : ℝ) ^ (3 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_add hkpos (-(5 / 8) : ℝ) 1).symm.trans
        (by norm_num : (k : ℝ) ^ (-(5 / 8 : ℝ) + 1) = (k : ℝ) ^ (3 / 8 : ℝ))
  apply (mul_le_mul_iff_left₀ (show 0 < 3 * (k : ℝ) by positivity)).mp
  calc
    _ = (m : ℝ) ^ (3 / 8 : ℝ) * ((k : ℝ) ^ (-(5 / 8) : ℝ) * k) := by ring
    _ ≤ (m : ℝ) := he ▸ hpower
    _ ≤ _ := hcount.trans_eq (mul_comm ..)

/-- A continuous periodic perturbation contributes its retained period mean
once per whole cell. The residual strip has zero mass. -/
theorem integral_retainedWeight_mul_periodic {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) :
    (∫ t in (0 : ℝ)..(k + ε), retainedWeight ε t * p t) =
      k * ∫ t in (0 : ℝ)..1, retainedWeight ε t * p t := by
  let f := fun t => retainedWeight ε t * p t
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_retainedWeight ε a b).mul_continuousOn hp.continuousOn
  have hf : Function.Periodic f 1 := (periodic_weight ε).mul per
  have hz : (∫ t in (0 : ℝ)..ε, f t) = 0 := by
    rw [interval_eq_const hε (v := 0) (fun t ht => by
      dsimp [f]; rw [(weight_on_period hε hε').1 ht, zero_mul])]
    ring
  have h := hf.intervalIntegral_add_zsmul_eq (k : ℤ) ε hi
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at h
  change (∫ t in (0 : ℝ)..(k + ε), f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε (k + ε)),
    hz, zero_add, add_comm (k : ℝ) ε, h, hf.intervalIntegral_add_eq ε 0, zero_add]

end SquarePacking.WastedSpace
