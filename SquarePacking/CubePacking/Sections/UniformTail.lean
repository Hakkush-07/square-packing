module

public import SquarePacking.CubePacking.Sections.AnalyticSections
public import SquarePacking.Geometry.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The tail area for two independent uniform coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking

def tailRegion (b c t : ℝ) : Set SquarePacking.Point :=
  rect 1 1 ∩ {p | b * p.1 + c * p.2 < t}

theorem measurableSet_tailRegion (b c t : ℝ) : MeasurableSet (tailRegion b c t) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt (by fun_prop) measurable_const)

/-- Area below the cut `b u + c v < t` in the unit square. -/
def uniformTail (b c t : ℝ) : ℝ := volume.real (tailRegion b c t)

private theorem rect_finite (x y : ℝ) : volume (rect x y) ≠ ∞ :=
  (isCompact_Icc.prod isCompact_Icc).measure_ne_top

private theorem real_rect {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    volume.real (rect x y) = x * y := by
  rw [measureReal_def, SquarePacking.Packing.volume_rect hx,
    ENNReal.toReal_ofReal (mul_nonneg hx hy)]

theorem measurePreserving_planar_reflection (v : SquarePacking.Point) :
    MeasurePreserving (fun p : SquarePacking.Point => v - p) volume volume :=
  ((volume : Measure ℝ).measurePreserving_sub_left v.1).prod
    ((volume : Measure ℝ).measurePreserving_sub_left v.2)

/-- Reflection through the center of the enclosing rectangle gives a disjoint copy of the
triangle cut off by the linear inequality. Its area is at most half the rectangle's area. -/
theorem uniformTail_quadratic {b c t : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c) :
    uniformTail b c t ≤ t ^ 2 / (2 * b * c) := by
  let S := tailRegion b c t
  let T := rect (t / b) (t / c)
  let v : SquarePacking.Point := (t / b, t / c)
  let reflect (p : SquarePacking.Point) := v - p
  have hS : S ⊆ T := by
    rintro p ⟨⟨hu, hv⟩, h⟩
    change b * p.1 + c * p.2 < t at h
    exact ⟨⟨hu.1, (le_div_iff₀ hb).mpr (by nlinarith [mul_nonneg hc.le hv.1])⟩,
      ⟨hv.1, (le_div_iff₀ hc).mpr (by nlinarith [mul_nonneg hb.le hu.1])⟩⟩
  have hR : reflect ⁻¹' S ⊆ T := by
    intro p hp
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := hS hp
    dsimp [reflect, v] at a b c d
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have disj : Disjoint S (reflect ⁻¹' S) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨_, hp⟩ ⟨_, hr⟩
    change b * p.1 + c * p.2 < t at hp
    change b * (t / b - p.1) + c * (t / c - p.2) < t at hr
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hc.ne'] at hr
    linarith
  have hmp : MeasurePreserving reflect volume volume := measurePreserving_planar_reflection v
  have he : volume.real (reflect ⁻¹' S) = volume.real S := by
    rw [measureReal_def, measureReal_def,
      hmp.measure_preimage (measurableSet_tailRegion ..).nullMeasurableSet]
  have hT : volume T ≠ ∞ := rect_finite _ _
  have h := measureReal_mono (μ := volume) (union_subset hS hR) hT
  rw [measureReal_union' disj (measurableSet_tailRegion ..)
    ((measure_mono hS).trans_lt hT.lt_top).ne
    ((measure_mono hR).trans_lt hT.lt_top).ne, he,
    show volume.real T = t / b * (t / c) from real_rect (by positivity) (by positivity)] at h
  change volume.real S ≤ _
  calc
    _ ≤ (t / b * (t / c)) / 2 := by linarith
    _ = _ := by ring

theorem uniformTail_bounds {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    TailBounds (uniformTail b c) b c where
  mono _ _ h := measureReal_mono (fun _ hp => ⟨hp.1, lt_of_lt_of_le hp.2 h⟩)
    ((measure_mono (inter_subset_left (s := rect 1 1))).trans_lt (rect_finite _ _).lt_top).ne
  zero t ht := by
    have h : tailRegion b c t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ht' : b * p.1 + c * p.2 < t := hp.2
      linarith [mul_nonneg hb hp.1.1.1, mul_nonneg hc hp.1.2.1]
    simp [uniformTail, h]
  one t := by
    calc
      uniformTail b c t ≤ volume.real (rect 1 1) :=
        measureReal_mono inter_subset_left (rect_finite _ _)
      _ = 1 := by rw [real_rect (by norm_num) (by norm_num)]; norm_num
  linear t _ hbp := by
    have h : tailRegion b c t ⊆ rect (t / b) 1 := by
      intro p hp
      have ht : b * p.1 + c * p.2 < t := hp.2
      exact ⟨⟨hp.1.1.1, (le_div_iff₀ hbp).mpr (by nlinarith [mul_nonneg hc hp.1.2.1])⟩, hp.1.2⟩
    calc
      uniformTail b c t ≤ volume.real (rect (t / b) 1) := measureReal_mono h (rect_finite _ _)
      _ = _ := by rw [real_rect (by positivity) (by norm_num), mul_one]
  quadratic _ := fun ht hb hc => uniformTail_quadratic ht hb hc

/-- Up to the median, the area cut off by a line is at most its height divided
by the full height. Above the first vertex the cut and its reflection occupy
disjoint parts of a rectangle of width `(2*y-c)/b`. -/
theorem uniformTail_half {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    SectionArea.HalfTail (uniformTail b c) (b + c) := by
  intro y hy hm ht
  have hb : 0 < b := by linarith
  by_cases hcy : y < c
  · have hc' := hy.trans_lt hcy
    apply (uniformTail_quadratic hy hb hc').trans
    rw [div_le_div_iff₀ (by positivity) ht]
    have h : y * (b + c) ≤ 2 * b * c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcy.le) ht.le, mul_nonneg hc (sub_nonneg.mpr hcb)]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]
  · let w := (2 * y - c) / b
    let v : SquarePacking.Point := (w, 1)
    let S := tailRegion b c y
    let T := rect w 1
    have hw : 0 ≤ w := div_nonneg (by linarith) hb.le
    have he : b * w = 2 * y - c := mul_div_cancel₀ _ hb.ne'
    have hS : S ⊆ T := by
      rintro p ⟨⟨h₁, h₂⟩, hp⟩
      change b * p.1 + c * p.2 < y at hp
      exact ⟨⟨h₁.1, (le_div_iff₀ hb).mpr (by nlinarith [mul_nonneg hc h₂.1])⟩, h₂⟩
    let reflect (p : SquarePacking.Point) := v - p
    have hR : reflect ⁻¹' S ⊆ T := by
      intro p hp
      obtain ⟨⟨a, b'⟩, ⟨c', d⟩⟩ := hS hp
      dsimp [reflect, v] at a b' c' d
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hd : Disjoint S (reflect ⁻¹' S) := by
      apply Set.disjoint_left.mpr
      rintro p ⟨_, h₁⟩ ⟨_, h₂⟩
      change b * p.1 + c * p.2 < y at h₁
      change b * (w - p.1) + c * (1 - p.2) < y at h₂
      linarith
    have hmp : MeasurePreserving reflect volume volume := measurePreserving_planar_reflection v
    have href : volume.real (reflect ⁻¹' S) = volume.real S := by
      rw [measureReal_def, measureReal_def,
        hmp.measure_preimage (measurableSet_tailRegion ..).nullMeasurableSet]
    have hT : volume T ≠ ∞ := rect_finite _ _
    have h := measureReal_mono (μ := volume) (union_subset hS hR) hT
    rw [measureReal_union' hd (measurableSet_tailRegion ..)
      ((measure_mono hS).trans_lt hT.lt_top).ne ((measure_mono hR).trans_lt hT.lt_top).ne,
      href, show volume.real T = w * 1 from real_rect hw zero_le_one] at h
    change volume.real S ≤ _
    apply (show volume.real S ≤ w / 2 by linarith).trans
    rw [le_div_iff₀ ht]
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith only [congrArg (· * (b + c)) he, mul_nonneg hc (sub_nonneg.mpr hm)]

/-- The certified bound on the two actual tails, throughout the range of section heights. -/
theorem uniformTail_section_le {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hl : (a + b + c) / 2 - 1 / 8 ≤ x) (hx : x ≤ 7 / 8) :
    a + uniformTail b c (b + c - x) + uniformTail b c (x - a) ≤ 1 :=
  SectionArea.selected_section_tails hc hcb hba hu (uniformTail_bounds (hc.trans hcb) hc)
    (uniformTail_half hc hcb) hl hx

/-- Projection of the section onto the two intrinsic coordinates with vertical components
`b,c`. Membership means that the first intrinsic coordinate can be chosen in `[0,1]`. -/
def sectionBand (a b c x : ℝ) : Set SquarePacking.Point :=
  rect 1 1 ∩ {p | b * p.1 + c * p.2 ∈ Icc (x - a) x}

theorem measurableSet_sectionBand (a b c x : ℝ) : MeasurableSet (sectionBand a b c x) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter (measurableSet_Icc.preimage (by fun_prop))

/-- The two omitted tails and the projected section cover the unit square. -/
theorem one_le_band_add_tails (a b c x : ℝ) :
    1 ≤ volume.real (sectionBand a b c x) + uniformTail b c (x - a) +
      uniformTail b c (b + c - x) := by
  let flip (p : SquarePacking.Point) := (1, 1) - p
  let U := flip ⁻¹' tailRegion b c (b + c - x)
  have hcover : rect 1 1 ⊆ (sectionBand a b c x ∪ tailRegion b c (x - a)) ∪ U := by
    intro p hp
    by_cases hl : b * p.1 + c * p.2 < x - a
    · exact Or.inl (Or.inr ⟨hp, hl⟩)
    by_cases hr : b * p.1 + c * p.2 ≤ x
    · exact Or.inl (Or.inl ⟨hp, le_of_not_gt hl, hr⟩)
    · right
      obtain ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩ := hp
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      all_goals dsimp [flip]; linarith
  have hflip : volume.real U = uniformTail b c (b + c - x) := by
    unfold U uniformTail
    rw [measureReal_def, measureReal_def,
      (measurePreserving_planar_reflection (1, 1)).measure_preimage
      (measurableSet_tailRegion ..).nullMeasurableSet]
  have hU : U ⊆ rect 1 1 := by
    intro p hp
    obtain ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩ := hp.1
    dsimp [flip] at h₁ h₂ h₃ h₄
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : sectionBand a b c x ∪ tailRegion b c (x - a) ∪ U ⊆ rect 1 1 :=
    union_subset (union_subset inter_subset_left inter_subset_left) hU
  have h := measureReal_mono (μ := volume) hcover
    ((measure_mono hsub).trans_lt (rect_finite 1 1).lt_top).ne
  rw [real_rect (by norm_num) (by norm_num), one_mul] at h
  have h₁ := measureReal_union_le (μ := volume) (sectionBand a b c x) (tailRegion b c (x - a))
  have h₂ := measureReal_union_le (μ := volume) (sectionBand a b c x ∪ tailRegion b c (x - a)) U
  rw [hflip] at h₂
  unfold uniformTail at *
  linarith

theorem sectionBand_reflect (a b c x : ℝ) :
    volume.real (sectionBand a b c (a + b + c - x)) = volume.real (sectionBand a b c x) := by
  let f (p : SquarePacking.Point) := (1, 1) - p
  have h : f ⁻¹' sectionBand a b c x = sectionBand a b c (a + b + c - x) := by
    ext p
    change (((0 ≤ 1 - p.1 ∧ 1 - p.1 ≤ 1) ∧ (0 ≤ 1 - p.2 ∧ 1 - p.2 ≤ 1)) ∧
        (x - a ≤ b * (1 - p.1) + c * (1 - p.2) ∧ b * (1 - p.1) + c * (1 - p.2) ≤ x)) ↔ _
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, ⟨h₅, h₆⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, ⟨h₅, h₆⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith⟩⟩
  rw [← h, measureReal_def, measureReal_def,
    (measurePreserving_planar_reflection (1, 1)).measure_preimage
    (measurableSet_sectionBand ..).nullMeasurableSet]

theorem le_projected_section_area {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hl : (a + b + c) / 2 - 1 / 8 ≤ x) (hx : x ≤ 7 / 8) :
    a ≤ volume.real (sectionBand a b c x) := by
  linarith [uniformTail_section_le hc hcb hba hu hl hx, one_le_band_add_tails a b c x]

end SquarePacking.CubePacking
