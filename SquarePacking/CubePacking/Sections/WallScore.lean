module

public import SquarePacking.CubePacking.Sections.BoundaryArea
public import SquarePacking.CubePacking.Sections.Caps

/-! # Half of the volume-and-surface score at a wall

The central plane divides the cube into equal volumes. The slab between the
central plane and height one fits in a prism in mixed physical and intrinsic
coordinates. This supplies the volume term in the wall estimate, while the two
planar tails control the section term.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking.UnitCube

/-- In a horizontal slab of thickness `d`, the cube's volume is at most `d / a`,
where `a > 0` is the vertical component of its first intrinsic axis. -/
theorem slab_volume_mul_le (q : UnitCube) {l u : ℝ} (hlu : l ≤ u) (ha : 0 < q.verticalRow 0) :
    q.verticalRow 0 * volume.real (q.closedTile ∩ {p | p 2 ∈ Icc l u}) ≤ u - l := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![q.verticalRow, ![0, 1, 0], ![0, 0, 1]]
  let L : Point3 := ![l - q.center 2, -(1 / 2), -(1 / 2)]
  let U : Point3 := ![u - q.center 2, 1 / 2, 1 / 2]
  have hLU : L ≤ U := by
    intro j
    fin_cases j <;> simp [L, U, hlu]
  have hd : LinearMap.det M.toLin' = q.verticalRow 0 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp [M]
  have hm (p : Point3) : M.toLin' (q.coord p) =
      ![p 2 - q.center 2, q.coord p 1, q.coord p 2] := by
    have he := q.height_displacement (q.coord p)
    change q.frame.symm (q.frame (p - q.center)) 2 = _ at he
    rw [q.frame.symm_apply_apply] at he
    rw [Matrix.toLin'_apply]
    ext j
    fin_cases j
    · simpa [M, Matrix.mulVec, dotProduct] using he.symm
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M]
  let T := q.coord ⁻¹' (M.toLin' ⁻¹' Icc L U)
  have hsub : q.closedTile ∩ {p | p 2 ∈ Icc l u} ⊆ T := by
    rintro p ⟨hp, hz⟩
    change M.toLin' (q.coord p) ∈ Icc L U
    rw [hm]
    have h₁ := abs_le.mp (mem_closedTile.mp hp 1)
    have h₂ := abs_le.mp (mem_closedTile.mp hp 2)
    constructor <;> intro j <;> fin_cases j
    · exact sub_le_sub_right hz.1 _
    · exact h₁.1
    · exact h₂.1
    · exact sub_le_sub_right hz.2 _
    · exact h₁.2
    · exact h₂.2
  have hmT : MeasurableSet (M.toLin' ⁻¹' Icc L U) :=
    measurableSet_Icc.preimage M.toLin'.continuous_of_finiteDimensional.measurable
  have hT : volume T = ENNReal.ofReal |(q.verticalRow 0)⁻¹| * volume (Icc L U) := by
    rw [show volume T = volume (M.toLin' ⁻¹' Icc L U) from
      q.measurePreserving_coord.measure_preimage hmT.nullMeasurableSet,
      Measure.addHaar_preimage_linearMap volume (hd.trans_ne ha.ne'), hd]
  have he : volume.real T = (u - l) / q.verticalRow 0 := by
    rw [measureReal_def, hT, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr ha), Real.volume_Icc_pi_toReal hLU, Fin.prod_univ_three]
    change _ * ((u - q.center 2 - (l - q.center 2)) * (1 / 2 - -(1 / 2)) * (1 / 2 - -(1 / 2))) = _
    ring
  have hfin : volume T ≠ ∞ := by
    rw [hT]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_ne_top
  have hle := (measureReal_mono (μ := volume) hsub hfin).trans_eq he
  simpa only [mul_comm] using (le_div_iff₀ ha).mp hle

theorem cap_volume_lower (q : UnitCube) (hc : q.center 2 ≤ 1) (ha : 0 < q.verticalRow 0) :
    q.verticalRow 0 / 2 + q.center 2 - 1 ≤
      q.verticalRow 0 * volume.real (q.closedTile ∩ {p | 1 ≤ p 2}) := by
  let S := q.closedTile ∩ {p : Point3 | p 2 ∈ Icc (q.center 2) 1}
  let T := q.closedTile ∩ {p : Point3 | 1 ≤ p 2}
  have hcover : q.closedTile ∩ {p : Point3 | q.center 2 ≤ p 2} ⊆ S ∪ T := by
    rintro p ⟨hp,hz⟩
    rcases le_total (p 2) 1 with h | h
    · exact Or.inl ⟨hp, hz, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hs : S ∪ T ⊆ q.closedTile := union_subset inter_subset_left inter_subset_left
  have hhalf : 1 / 2 ≤ volume.real (q.closedTile ∩ {p | q.center 2 ≤ p 2}) := by
    rw [← q.upperCap_center_eq_half]
    exact measureReal_mono (s₁ := q.upperCap (q.center 2))
      (fun p hp => ⟨hp.1, (show q.center 2 < p 2 from hp.2).le⟩)
      ((measure_mono (inter_subset_left (s := q.closedTile))).trans_lt (by simp)).ne
  have h := (hhalf.trans (measureReal_mono (μ := volume) hcover
    ((measure_mono hs).trans_lt (by simp)).ne)).trans (measureReal_union_le S T)
  have hh := mul_le_mul_of_nonneg_left h ha.le
  have ht : q.verticalRow 0 * volume.real S ≤ 1 - q.center 2 := q.slab_volume_mul_le hc ha
  change _ ≤ q.verticalRow 0 * volume.real T
  linarith

private theorem wall_tails {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c)
    (hl : a + b + c - 1 ≤ x) (hx : x ≤ (a + b + c) / 2) :
    a + F (b + c - x) + F (x - a) ≤ 1 + max 0 (2 * x - (b + c)) := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  have hδ : (1 + b) * (1 - a) ≤ b * (b + c) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr ha₁),
      mul_nonneg hc (sub_nonneg.mpr hcb)]
  have hpos := le_max_left (0 : ℝ) (2 * x - (b + c))
  have hvol := le_max_right (0 : ℝ) (2 * x - (b + c))
  rcases eq_or_lt_of_le hb with hbz | hbp
  · have hcz : c = 0 := by linarith
    have haz : a = 1 := by nlinarith [sq_nonneg (a - 1)]
    linarith [hF.zero (b + c - x) (by linarith), hF.zero (x - a) (by linarith)]
  by_cases hB : b + c ≤ 1
  · by_cases hxa : x ≤ a
    · have ht := (hF.mono (show b + c - x ≤ 1 - a by linarith)).trans
          (hF.linear _ (by linarith) hbp)
      have hδ' : (1 - a) / b ≤ b + c - (1 - a) := (div_le_iff₀ hbp).mpr (by nlinarith)
      linarith [hF.zero (x - a) (by linarith)]
    · have h₁ := hF.linear (b + c - x) (by linarith) hbp
      have h₂ := hF.linear (x - a) (by linarith) hbp
      have hsum : F (b + c - x) + F (x - a) ≤ (b + c - a) / b := by
        have h := add_le_add h₁ h₂
        rwa [← add_div, show b + c - x + (x - a) = b + c - a by ring] at h
      have hδ' : (b + c - a) / b ≤ 1 + a - (b + c) := by
        apply (div_le_iff₀ hbp).mpr
        nlinarith [mul_nonneg (show 0 ≤ 1 - (b + c) by linarith) (show 0 ≤ 1 + 2*b by positivity)]
      linarith
  · have hcp : 0 < c := by linarith
    have hba' : 0 ≤ b + c - a := by linarith
    have hbc : b + c - a ≤ 2 * b * c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a - c by linarith),
        mul_nonneg (show 0 ≤ a - 1/2 by linarith) hba']
    have h₁ : 0 ≤ b + c - x := by linarith
    have h₂ : 0 ≤ x - a := by linarith
    have hsq : (b + c - x) ^ 2 + (x - a) ^ 2 ≤ (1 - a) * (b + c - a) := by
      nlinarith [mul_nonneg h₁ (show 0 ≤ (1 - a) - (b + c - x) by linarith),
        mul_nonneg h₂ (show 0 ≤ (1 - a) - (x - a) by linarith)]
    have hq : F (b + c - x) + F (x - a) ≤ 1 - a := by
      refine (add_le_add (hF.quadratic _ h₁ hbp hcp) (hF.quadratic _ h₂ hbp hcp)).trans ?_
      rw [← add_div]
      apply (div_le_iff₀ (by positivity : 0 < 2 * b * c)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr ha₁)]
    linarith

private theorem wall_score_of_sorted (q : UnitCube) (hn : ∀ j, 0 ≤ q.verticalRow j)
    (hs : Antitone q.verticalRow) (hf : ∀ p ∈ q.closedTile, 0 ≤ p 2) (hc : q.center 2 ≤ 1) :
    1 / 2 ≤ q.boundaryScore := by
  let a := q.verticalRow 0
  let b := q.verticalRow 1
  let c := q.verticalRow 2
  have hu : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by simpa [Fin.sum_univ_three] using q.sum_sq_verticalRow
  have hb : 0 ≤ b := hn 1
  have hc₀ : 0 ≤ c := hn 2
  have hba : b ≤ a := hs (show (0 : Fin 3) ≤ 1 by decide)
  have hcb : c ≤ b := hs (show (1 : Fin 3) ≤ 2 by decide)
  have ha : 0 < a := by
    by_contra! hz
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    have hc' : c = 0 := by linarith
    simp [ha', hb', hc'] at hu
  have hlo : (a + b + c) / 2 ≤ q.center 2 := by
    simpa [Fin.sum_univ_three] using q.height_above_floor hf
  let x := (a + b + c) / 2 + q.center 2 - 1
  have htail := wall_tails hc₀ hcb hba hu (uniformTail_bounds hb hc₀)
    (x := x) (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  have hband := one_le_band_add_tails a b c x
  let V := volume.real (q.closedTile ∩ {p : Point3 | 1 ≤ p 2})
  have hV : max 0 (2 * x - (b + c)) ≤ 2 * a * V := by
    apply max_le (mul_nonneg (by positivity) measureReal_nonneg)
    have h : a / 2 + q.center 2 - 1 ≤ a * V := q.cap_volume_lower hc ha
    dsimp only [x]
    linarith
  have harea : a * volume.real (q.sectionAt 1) = volume.real (sectionBand a b c x) := by
    rw [q.section_area_eq 1 ha, Fin.sum_univ_three]
    change a * (a⁻¹ * volume.real (sectionBand a b c (1 - q.center 2 + (a+b+c)/2))) = _
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [show x = a + b + c - (1 - q.center 2 + (a + b + c)/2) by dsimp [x]; ring,
      sectionBand_reflect]
  apply (mul_le_mul_iff_right₀ ha).mp
  change a * (1 / 2) ≤ a * (V + volume.real (q.sectionAt 1) / 2)
  linarith only [htail, hband, hV, harea]

/-- Lemma 4.2. A unit cube above the floor whose center is at height at most one
has boundary score at least one half, for every orientation. -/
theorem half_le_boundaryScore (q : UnitCube) (hf : ∀ p ∈ q.closedTile, 0 ≤ p 2)
    (hc : q.center 2 ≤ 1) : 1 / 2 ≤ q.boundaryScore := by
  obtain ⟨q', hcenter, htile, hn, hs⟩ := q.exists_sorted
  have h := q'.wall_score_of_sorted hn hs (fun p hp => hf p (htile ▸ hp)) (hcenter ▸ hc)
  simpa only [boundaryScore, sectionAt, htile] using h

end SquarePacking.CubePacking.UnitCube
