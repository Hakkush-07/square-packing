module

public import SquarePacking.CubePacking.Sections.Reflection
public import SquarePacking.CubePacking.Sections.WallSections

/-! # Cap compensation from the general hypercube section profile -/

public section

open MeasureTheory

namespace SquarePacking.CubePacking.UnitCube

/-- Reflect the bottom-cap estimate at the origin to cover an upper cap. -/
theorem upperCap_le_half_section (q : UnitCube) {t : ℝ} (ht : q.center 2 ≤ t) :
    volume.real (q.upperCap t) ≤ volume.real (q.sectionAt t) / 2 := by
  have hc : -t ≤ (q.reflect 0).center 2 := by
    change -t ≤ 0 - q.center 2
    simpa only [zero_sub] using (neg_le_neg ht)
  have h := (q.reflect 0).lowerCap_le_half_section hc
  have twice : (q.reflect 0).reflect 0 = q := by simp [reflect]
  rw [← zero_sub t, ← upperCap_reflect, twice, section_area_reflect, sub_sub_cancel] at h
  exact h

end SquarePacking.CubePacking.UnitCube
