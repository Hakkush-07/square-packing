module

public import SquarePacking.CubePacking.Sections.Orientation
public import SquarePacking.CubePacking.Sections.SliceGeometry

/-! # Area of a boundary cube's selected section, for all orientations -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking.UnitCube

private theorem le_sectionArea_of_band (q : UnitCube) {s z t : ℝ} (hQ : q.closedTile ⊆ container s)
    (h : ∀ a b c : ℝ, 0 ≤ c → c ≤ b → b ≤ a → a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      (a + b + c) / 2 ≤ q.center 2 → q.center 2 + (a + b + c) / 2 ≤ s →
      t * a ≤ volume.real (sectionBand a b c (z - q.center 2 + (a + b + c) / 2))) :
    t ≤ volume.real (q.sectionAt z) := by
  obtain ⟨q', hcenter, htile, hn, hs⟩ := q.exists_sorted
  have hsum := q'.sum_sq_verticalRow
  rw [Fin.sum_univ_three] at hsum
  have ha := hn 0
  have hb := hn 1
  have hc := hn 2
  have hab := hs (show (0 : Fin 3) ≤ 1 by decide)
  have hbc := hs (show (1 : Fin 3) ≤ 2 by decide)
  have hpos : 0 < q'.verticalRow 0 := by
    by_contra! hzero
    have h₀ : q'.verticalRow 0 = 0 := by linarith
    have h₁ : q'.verticalRow 1 = 0 := by linarith
    have h₂ : q'.verticalRow 2 = 0 := by linarith
    simp [h₀, h₁, h₂] at hsum
  have hext := q'.height_bounds_of_contained (htile ▸ hQ)
  rw [Fin.sum_univ_three, hcenter] at hext
  have harea := h _ _ _ hc hbc hab hsum hext.1 hext.2
  have hsec : q.sectionAt z = q'.sectionAt z := by rw [sectionAt, sectionAt, htile]
  rw [hsec, q'.section_area_eq z hpos, Fin.sum_univ_three, hcenter, inv_mul_eq_div]
  exact (le_div_iff₀ hpos).mpr harea

/-- Lemma 5.1 at the lower wall, including directions with zero components. -/
theorem one_le_lower_section_area (q : UnitCube) {s : ℝ} (hQ : q.closedTile ⊆ container s)
    (hcenter : q.center 2 ≤ 1) : 1 ≤ volume.real (q.sectionAt (7 / 8)) := by
  apply q.le_sectionArea_of_band hQ
  intro a b c hc hcb hba hunit hlo _
  simpa using le_projected_section_area hc hcb hba hunit
    (x := 7 / 8 - q.center 2 + (a + b + c) / 2) (by linarith) (by linarith)

/-- Lemma 5.1 at the upper wall, obtained by reflecting the projected section. -/
theorem one_le_upper_section_area (q : UnitCube) {s : ℝ} (hQ : q.closedTile ⊆ container s)
    (hcenter : s - 1 ≤ q.center 2) : 1 ≤ volume.real (q.sectionAt (s - 7 / 8)) := by
  apply q.le_sectionArea_of_band hQ
  intro a b c hc hcb hba hunit _ hhi
  let x := s - 7 / 8 - q.center 2 + (a + b + c) / 2
  rw [one_mul, ← sectionBand_reflect a b c x]
  apply le_projected_section_area hc hcb hba hunit <;> dsimp [x] <;> linarith

/-- Every unit cube in the side-two container cuts its middle plane in area at least `2/3`.
This estimate suffices for the side-two instance of the transfer theorem. -/
theorem two_thirds_le_midplane_area (q : UnitCube) (hQ : q.closedTile ⊆ container 2) :
    2 / 3 ≤ volume.real (q.sectionAt 1) := by
  apply q.le_sectionArea_of_band hQ
  intro a b c hc hcb hba hunit hlo hhi
  let x := 1 - q.center 2 + (a + b + c) / 2
  have htail := SectionArea.middle_section_tails hc hcb hba hunit
    (uniformTail_bounds (hc.trans hcb) hc) (uniformTail_half hc hcb) (x := x)
    (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  linarith [one_le_band_add_tails a b c x]

end SquarePacking.CubePacking.UnitCube
