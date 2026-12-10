module

public import SquarePacking.HypercubePacking.NearCentral
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The middle plane of a side-two container -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking

namespace UnitCube

variable {m : ℕ} (q : UnitCube (m + 1))

/-- Containment bounds the center from both sides by half the vertical extent. -/
theorem center_height_bounds {x : ℝ} (hq : q.closedTile ⊆ container (m + 1) x) :
    UniformBand.radius (q.heightRow 0) ≤ q.center 0 ∧
      q.center 0 ≤ x - UniformBand.radius (q.heightRow 0) := by
  obtain ⟨p, hp, he, _⟩ := q.exists_lowest_vertex 0
  have hr : q.center + q.center - p ∈ q.closedTile := by
    have h : q.coord (q.center + q.center - p) = -q.coord p := by
      simp only [coord, show q.center + q.center - p - q.center = -(p - q.center) by abel, map_neg]
    simpa only [mem_closedTile, h, Pi.neg_apply, abs_neg] using mem_closedTile.mp hp
  have hlo := (hq hp).1 0
  have hhi := (hq hr).2 0
  change (0 : ℝ) ≤ p 0 at hlo
  change q.center 0 + q.center 0 - p 0 ≤ x at hhi
  unfold UniformBand.radius
  constructor <;> linarith

/-- Select a largest normal component. The remaining squared components bound
their total absolute width from below. -/
theorem exists_dominant_axis :
    ∃ j : Fin (m + 1), let a := |q.heightRow 0 j|
      let b := j.removeNth (q.heightRow 0)
      let t := 2 * UniformBand.radius b
      (∀ i, |q.heightRow 0 i| ≤ a) ∧ 0 < a ∧ a ≤ 1 ∧
        2 * UniformBand.radius (q.heightRow 0) = a+t ∧ 1 ≤ a*(a+t) ∧
        1 ≤ a^2+t^2 ∧ a^2 + ∑ i, b i ^ 2 = 1 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |q.heightRow 0 i|)
    Finset.univ_nonempty
  let a := |q.heightRow 0 j|
  let b := j.removeNth (q.heightRow 0)
  let t := 2 * UniformBand.radius b
  have hmax (i) : |q.heightRow 0 i| ≤ a := hj i (Finset.mem_univ i)
  have hs : a^2 + ∑ i, b i ^ 2 = 1 := by
    simpa only [a, b, Fin.removeNth, sq_abs, Fin.sum_univ_succAbove _ j] using q.sum_sq_heightRow 0
  have ha : 0 < a := by
    obtain ⟨i,hi⟩ := q.exists_heightRow_ne_zero
    exact (abs_pos.mpr hi).trans_le (hmax i)
  have ht : t = ∑ i, |b i| := by unfold t UniformBand.radius; ring
  have hw : 2 * UniformBand.radius (q.heightRow 0) = a+t := by
    unfold UniformBand.radius
    rw [Fin.sum_univ_succAbove _ j, ht]
    change 2 * ((a + ∑ i, |b i|) / 2) = _
    ring
  have hprod := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (hmax (j.succAbove i)) (abs_nonneg (b i))
  change (∑ i, |b i| * |b i|) ≤ ∑ i, a * |b i| at hprod
  simp only [← sq, sq_abs, ← Finset.mul_sum, ← ht] at hprod
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |b i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs, ← ht] at hsq
  refine ⟨j, hmax, ha, ?_, hw, ?_, ?_, hs⟩
  · nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (b i)), sq_nonneg (a-1)]
  · nlinarith only [hprod, hs]
  · linarith

/-- The near-central estimate for the geometric slice of the tile itself. -/
theorem one_le_nearCentral (hw : UniformBand.radius (q.heightRow 0) ≤ 1)
    {s : ℝ} (hs : |s| ≤ 1 / 8) : 1 ≤ q.sectionArea s := by
  obtain ⟨j,_,ha,ha',he,hprod,_,hsq⟩ := q.exists_dominant_axis
  let a := |q.heightRow 0 j|
  let b := j.removeNth (q.heightRow 0)
  have ha₂ : 1/2 ≤ a := by
    change 1 ≤ a * (a + 2 * UniformBand.radius b) at hprod
    have ht : a + 2*UniformBand.radius b ≤ 2 := by linarith only [he,hw]
    nlinarith only [hprod, mul_nonneg ha.le (sub_nonneg.mpr ht)]
  have hm := UniformBand.near_central_mass (v := b) ha₂ ha' hs hsq
  have hf := q.normal_mul_sectionArea j (abs_ne_zero.mp ha.ne') s
  change a * q.sectionArea s = UniformBand.mass b (a/2) s at hf
  apply (mul_le_mul_iff_right₀ ha).mp
  change a * 1 ≤ _
  linarith

private theorem tail_allowance {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t)
    (hsq : 1 ≤ a ^ 2 + t ^ 2) :
    (1 - a) * (1 + Real.sqrt 2) ≤ t * (1 + Real.sqrt 2 - 2 * a) := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr₁ : 1 ≤ Real.sqrt 2 := by norm_num
  apply (sq_le_sq₀ (by positivity) (mul_nonneg ht (by linarith))).mp
  have hid :
      (t * (1 + Real.sqrt 2 - 2 * a)) ^ 2 - ((1 - a) * (1 + Real.sqrt 2)) ^ 2 =
        (t ^ 2 + a ^ 2 - 1) * (1 + Real.sqrt 2 - 2 * a) ^ 2 +
          a * (1 - a) * (2 * a - Real.sqrt 2) ^ 2 := by
    linear_combination (a - a ^ 2) * hr
  linarith only [hid, mul_nonneg (by linarith : 0 ≤ t ^ 2 + a ^ 2 - 1)
    (sq_nonneg (1 + Real.sqrt 2 - 2 * a)),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg (2 * a - Real.sqrt 2))]

private theorem clipped_middle_width {a t s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t)
    (hprod : 1 ≤ a * (a + t)) (hsq : 1 ≤ a ^ 2 + t ^ 2) (hw : a + t ≤ 7 / 4)
    (hs : |s| ≤ 1 - (a + t) / 2) :
    2 * a * t ≤ (min (t / 2) (a / 2 - s) + min (t / 2) (a / 2 + s)) * (1 + Real.sqrt 2) := by
  have hr : 19 / 14 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hpos : 0 ≤ 1 + Real.sqrt 2 := by positivity
  have ha₀ : 4 / 7 ≤ a := by nlinarith only [hprod, mul_nonneg ha (sub_nonneg.mpr hw)]
  have hboth := mul_le_mul_of_nonneg_left (by linarith : 2 * t ≤ 1 + Real.sqrt 2) ha
  have hfull := mul_le_mul_of_nonneg_right (by linarith : 2 * a ≤ 1 + Real.sqrt 2) ht
  have hone := tail_allowance ha ha' ht hsq
  have hlo := mul_le_mul_of_nonneg_right (abs_le.mp hs).1 hpos
  have hhi := mul_le_mul_of_nonneg_right (abs_le.mp hs).2 hpos
  rcases le_total (t / 2) (a / 2 - s) with hp | hp <;>
    rcases le_total (t / 2) (a / 2 + s) with hq | hq
  · rw [min_eq_left hp, min_eq_left hq]; linarith only [hfull]
  · rw [min_eq_left hp, min_eq_right hq]; linarith only [hone, hlo]
  · rw [min_eq_right hp, min_eq_left hq]; linarith only [hone, hhi]
  · rw [min_eq_right hp, min_eq_right hq]; linarith only [hboth]

/-- Every unit hypercube in a box of side two has a middle section of
volume at least `2 / (1 + √2)`, including sections through a facet. -/
theorem middle_section_lower (hq : q.closedTile ⊆ container (m + 1) 2) :
    2 / (1 + Real.sqrt 2) ≤ volume.real (q.sectionAt 1) := by
  obtain ⟨j, _, ha, ha', hw, hprod, hsq, _⟩ := q.exists_dominant_axis
  let a := |q.heightRow 0 j|
  let b := j.removeNth (q.heightRow 0)
  let t := 2 * UniformBand.radius b
  let s := 1 - q.center 0
  change 2 * UniformBand.radius (q.heightRow 0) = a + t at hw
  change 1 ≤ a * (a + t) at hprod
  change 1 ≤ a ^ 2 + t ^ 2 at hsq
  change 0 < a at ha
  change a ≤ 1 at ha'
  have ⟨hl, hu⟩ := q.center_height_bounds hq
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (UniformBand.radius_nonneg b)
  have hS : |s| ≤ 1 - (a + t) / 2 := abs_le.mpr (by dsimp [s]; constructor <;> linarith)
  have hden : 0 < 1 + Real.sqrt 2 := by positivity
  have hc : 2 / (1 + Real.sqrt 2) ≤ 1 := by
    rw [div_le_iff₀ hden, one_mul]; linarith [show 1 ≤ Real.sqrt 2 by norm_num]
  have harea : q.sectionArea s = volume.real (q.sectionAt 1) := by
    simp [UnitCube.sectionArea, UnitCube.sectionDensity, measureReal_def, s]
  rw [← harea]
  by_cases hw' : 7 / 4 ≤ a + t
  · exact hc.trans (q.one_le_nearCentral (by linarith) (by linarith only [hS, hw']))
  have hs : |s| ≤ a / 2 := by
    apply hS.trans
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [hprod, sq_nonneg (1 - a)]
  have hf := q.normal_mul_sectionArea j (abs_ne_zero.mp ha.ne') s
  change a * q.sectionArea s = UniformBand.mass b (a / 2) s at hf
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [hf]
  by_cases hb : b = 0
  · rw [hb, UniformBand.mass_zero_coefficients hs]
    exact (mul_le_of_le_one_right ha.le hc).trans ha'
  have htp : 0 < t := mul_pos (by norm_num) (UniformBand.radius_pos hb)
  have hm := UniformBand.mass_lower hb hs
  change _ / t ≤ _ at hm
  have hR : UniformBand.radius b = t / 2 := by dsimp [t]; ring
  rw [hR] at hm
  apply le_trans _ hm
  rw [le_div_iff₀ htp, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith only [clipped_middle_width ha.le ha' ht hprod hsq (le_of_not_ge hw') hS]

end UnitCube

/-- In every dimension at least two, deleting one tile from the side-two
grid still requires side two. -/
theorem minimumSide_two_pow_sub_one {m : ℕ} [NeZero m] :
    minimumSide (m + 1) (2 ^ (m + 1) - 1) = 2 := by
  exact minimumSide_pow_sub_one_of_middle fun q => q.middle_section_lower

/-- The sharper side-two estimate for the last number of deletions still
requiring the original side, in the paper's ceiling form. -/
theorem cStar_two_lower {d : ℕ} (hd : 2 ≤ d) :
    2 ^ d - ⌈(1 + Real.sqrt 2) * (2 : ℝ) ^ (d - 2)⌉₊ ≤ cStar d 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := middle_section_count (m := m + 1) (fun q => q.middle_section_lower)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ] at h
  have hn : strictPackingNumber (m + 2) 2 < ⌈(1 + Real.sqrt 2) * (2 : ℝ) ^ m⌉₊ :=
    Nat.lt_ceil.mpr (by linarith only [h])
  have he := packingDeficiency_eq_cStar_add_one (d := m + 2) (by decide : 0 < 2)
  unfold packingDeficiency at he
  simp only [Nat.add_sub_cancel]
  omega

/-- At the first count excluded by the middle-section bound, the least
container side is exactly two. -/
theorem minimumSide_two_ceil {d : ℕ} (hd : 2 ≤ d) :
    minimumSide d ⌈(1 + Real.sqrt 2) * (2 : ℝ) ^ (d - 2)⌉₊ = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  have h := middle_section_count (m := m + 1) (fun q => q.middle_section_lower)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ] at h
  apply (minimumSide_eq_integer_iff (by decide : 0 < 2) (Nat.ceil_le.mpr ?_)).mpr
  · exact Nat.lt_ceil.mpr (by linarith only [h])
  · push_cast
    rw [pow_add]; norm_num
    nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)
      (show 0 ≤ 3 - Real.sqrt 2 by norm_num [Real.sqrt_le_iff])]

end SquarePacking.HypercubePacking
