module

public import SquarePacking.HypercubePacking.MiddleSection
public import SquarePacking.HypercubePacking.NearCentral

/-! # The two boundary estimates in the strip count -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking.UnitCube

variable {m : ℕ} (q : UnitCube (m + 1))

private theorem dominant_width {a t : ℝ} (ha : 0 < a) (hp : 1 ≤ a * (a + t)) :
    1-(a + t)/2 ≤ a/2 := by
  apply (mul_le_mul_iff_right₀ ha).mp
  nlinarith only [hp, sq_nonneg (1-a)]

private theorem small_extent_product {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (ha' : a ≤ 1) (ht' : t ≤ 1) (hsum : 1 ≤ a + t) (hsq : 1 ≤ a ^ 2 + t ^ 2) :
    (1-a)*(1-t) ≤ 1/8 := by
  have hu : 0 ≤ 1-a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (by linarith : 0 ≤ 1+a)]
  have hv : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ 1+t)]
  have h₁ : 4*(1-a^2)*(1-t^2) ≤ 1 := by
    nlinarith only [sq_nonneg (a^2-t^2),
      mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1+(1-a^2)+(1-t^2) by linarith)]
  have h₂ : 2 ≤ (1+a)*(1+t) := by nlinarith only [hsum,mul_nonneg ha ht]
  nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr ht'))]

/-- At the counting plane seven eighths of a unit from a wall, a tile
centered in the unit boundary strip contributes section volume at least one. -/
theorem one_le_boundary_section {z : ℝ} (hl : UniformBand.radius (q.heightRow 0) ≤ z)
    (hz : z ≤ 1) : 1 ≤ q.sectionArea (7/8-z) := by
  by_cases hz' : 3/4 ≤ z
  · exact q.one_le_nearCentral (hl.trans hz) (abs_le.mpr (by constructor <;> linarith))
  obtain ⟨j,_,ha,ha',he,hprod,hsq,_⟩ := q.exists_dominant_axis
  let a := |q.heightRow 0 j|
  let b := j.removeNth (q.heightRow 0)
  let t := 2 * UniformBand.radius b
  let S := 7/8-(a + t)/2
  change 2 * UniformBand.radius (q.heightRow 0) = a + t at he
  change 1 ≤ a * (a + t) at hprod
  change 1 ≤ a ^ 2 + t ^ 2 at hsq
  change 0 < a at ha
  change a ≤ 1 at ha'
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (UniformBand.radius_nonneg b)
  have hw : a + t < 3/2 := by linarith
  have ha₃ : 2/3 < a := by nlinarith only [hprod, mul_pos ha (sub_pos.mpr hw)]
  have ht' : t ≤ 7/8 := by linarith
  have hwide := dominant_width ha hprod
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have hSr : |S| ≤ a/2 := by rw [abs_of_nonneg hS]; dsimp [S]; linarith
  have hsum : 1 ≤ a + t := by
    nlinarith only [hprod,mul_nonneg (sub_nonneg.mpr ha') (add_nonneg ha.le ht)]
  have hdt := small_extent_product ha.le ht ha' (by linarith : t ≤ 1) hsum hsq
  have hcomp : 1 ≤ q.sectionArea S := by
    have hf := q.normal_mul_sectionArea j (abs_ne_zero.mp ha.ne') S
    change a * q.sectionArea S = UniformBand.mass b (a/2) S at hf
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_one,hf]
    by_cases hb : b = 0
    · rw [hb, UniformBand.mass_zero_coefficients hSr]; exact ha'
    have htp : 0 < t := mul_pos (by norm_num) (UniformBand.radius_pos hb)
    have hm := UniformBand.mass_lower hb hSr
    have hR : UniformBand.radius b = t/2 := by unfold t; ring
    change _ / t ≤ _ at hm
    have hn := (div_le_iff₀ htp).mp hm
    rw [hR,min_eq_left (show t/2 ≤ a/2+S by dsimp [S]; linarith)] at hn
    apply (mul_le_mul_iff_left₀ htp).mp
    rcases le_total (t/2) (a/2-S) with h | h
    · rw [min_eq_left h] at hn
      nlinarith only [hn,mul_nonneg ht (sub_nonneg.mpr ha')]
    · rw [min_eq_right h] at hn
      dsimp [S] at hn ⊢
      nlinarith only [hn,hdt]
  exact hcomp.trans (q.antitoneOn_sectionArea (show 0 ≤ 7/8-z by linarith) hS
    (by dsimp [S]; linarith))

private theorem defect_width {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t)
    (hprod : 1 ≤ a * (a + t)) (hsq : 1 ≤ a ^ 2 + t ^ 2) :
    (1-a)*(1+t) ≤ t^2 := by
  rcases le_total t a with h | h
  · nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr h)]
  · have h₁ : (1-a)*(1+a) ≤ a*t := by nlinarith only [hprod]
    have h₂ : a*(1+t) ≤ t*(1+a) := by linarith
    apply (mul_le_mul_iff_right₀ (show 0 < 1+a by linarith)).mp
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+t by linarith),
      mul_le_mul_of_nonneg_right h₂ ht]

/-- Between a boundary center and the strip face, half the end section
covers the integral swept out from the center. -/
theorem primitive_le_half_boundary {s : ℝ} (hs : 0 ≤ s)
    (hw : s ≤ 1 - UniformBand.radius (q.heightRow 0)) :
    ∫ u in 0..s, q.sectionArea u ≤ q.sectionArea s / 2 := by
  obtain ⟨j,_,ha,ha',he,hprod,hsq,_⟩ := q.exists_dominant_axis
  let a := |q.heightRow 0 j|
  let b := j.removeNth (q.heightRow 0)
  let t := 2 * UniformBand.radius b
  let S := 1-(a + t)/2
  change 2 * UniformBand.radius (q.heightRow 0) = a + t at he
  change 1 ≤ a * (a + t) at hprod
  change 1 ≤ a ^ 2 + t ^ 2 at hsq
  change 0 < a at ha
  change a ≤ 1 at ha'
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (UniformBand.radius_nonneg b)
  have hsz : s ≤ S := by dsimp [S]; linarith
  have hS := hs.trans hsz
  have hR : UniformBand.radius b = t/2 := by unfold t; ring
  have ha₂ : 1/2 ≤ a := by nlinarith only [hprod,mul_nonneg ha.le (show 0 ≤ 2-(a + t) by linarith)]
  have hj := abs_ne_zero.mp ha.ne'
  have hf (u : ℝ) : a * q.sectionArea u = UniformBand.mass b (a/2) u :=
    q.normal_mul_sectionArea j hj u
  have hi := intervalIntegral.integral_mono_on hs
    q.integrable_sectionArea.intervalIntegrable (intervalIntegrable_const (c := 1/a))
    (fun u _ => (le_div_iff₀ ha).mpr (by
      rw [mul_comm, hf]; exact UniformBand.mass_le_one ..))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hr : |S| ≤ a/2 := by rw [abs_of_nonneg hS]; exact dominant_width ha hprod
  have hbig : 2*S ≤ UniformBand.mass b (a/2) S := by
    by_cases hb : b = 0
    · rw [hb, UniformBand.mass_zero_coefficients hr]
      linarith only [(abs_le.mp hr).2, ha']
    have htp : 0 < t := mul_pos (by norm_num) (UniformBand.radius_pos hb)
    have hm := UniformBand.mass_lower hb hr
    change _ / t ≤ _ at hm
    have hn := (div_le_iff₀ htp).mp hm
    rw [hR, min_eq_right (show a/2-S ≤ t/2 by dsimp [S]; linarith)] at hn
    apply (mul_le_mul_iff_left₀ htp).mp
    rcases le_total t 1 with h | h
    · rw [min_eq_left (show t/2 ≤ a/2+S by dsimp [S]; linarith)] at hn
      dsimp [S] at hn ⊢
      nlinarith only [hn,defect_width ha.le ha' ht hprod hsq]
    · rw [min_eq_right (show a/2+S ≤ t/2 by dsimp [S]; linarith)] at hn
      dsimp [S] at hn ⊢
      nlinarith only [hn,sq_nonneg (t-1),mul_nonneg ha.le (sub_nonneg.mpr h),ha₂]
  rw [← hf] at hbig
  have hmon := q.antitoneOn_sectionArea hs hS hsz
  have scaled := mul_le_mul_of_nonneg_left hmon ha.le
  have his := mul_le_mul_of_nonneg_left hi ha.le
  rw [show a * (s*(1/a)) = s by field_simp] at his
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [his,scaled,hbig,hsz]

end SquarePacking.HypercubePacking.UnitCube
