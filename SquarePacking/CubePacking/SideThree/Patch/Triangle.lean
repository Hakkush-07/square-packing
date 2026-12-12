module

public import SquarePacking.CubePacking.SideThree.Patch.Triangle.Facets
public import SquarePacking.CubePacking.SideThree.Patch.Triangle.Certificate

/-! # The two-small-coordinate case of the corner patch -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

namespace Triangle

private theorem different {R : Mat} (hr : IsFrame R) {u a b c d : ℝ}
    (hu : |u| ≤ margin R 0) (hd : (a - c) ^ 2 + (b - d) ^ 2 ≤ 1)
    (hm : ((a + c) / 2) ^ 2 + ((b + d) / 2) ^ 2 ≤ (393 / 1000 : ℝ) ^ 2) {j k : Axis}
    (ha : 1 / 2 < |slab R u a b j|) (hb : 1 / 2 < |slab R u c d k|) : j ≠ k := by
  rintro rfl
  apply distinct_of_between ha hb (slab_gap hr j hd) (inside_disk_393 hr hu hm j)
    (α := 1) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  unfold slab
  ring

theorem test_of_cover (hc : Covered root) : TriangleTest := by
  intro R x y z h hx hs hy
  have hu := half_offset h.frame (by linarith) h.wallX
  have hz := (h.small_pair hy (lt_of_le_of_lt hs hy)).2.2
  by_contra hm
  have r := region h hu hy hs hm
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R (x - 1 / 2) (y - 1 / 2) z j| := by
    simpa [Inside, slab] using h.missZ
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R (x - 1 / 2) y (z - 1 / 2) k| := by
    simpa [Inside, slab] using h.missY
  obtain ⟨l, hl⟩ : ∃ l, 1 / 2 < |slab R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40) l| := by
    simpa [Inside, slab] using hm
  refine impossible hc h.frame hu r ?_ ?_ ?_ hj hk hl
  · apply different h.frame hu (by ring_nf; norm_num) _ hj hk
    linarith only [sq_within (x := (y - 1 / 2 + y) / 2) (r := 1 / 4) (by linarith) (by linarith),
      sq_within (x := (z + (z - 1 / 2)) / 2) (r := 1 / 4) (by linarith) (by linarith)]
  · apply different h.frame hu (by ring_nf; norm_num) _ hk hl
    linarith only [sq_within (x := (y+(y-31/40))/2) (r := 9/80) (by linarith) (by linarith),
      sq_within (x := (z - 1 / 2 + (z - 31 / 40)) / 2) (r := 27 / 100) (by linarith) (by linarith)]
  · apply different h.frame hu (by ring_nf; norm_num) _ hl hj
    linarith only [sq_within (x := (y-31/40+(y-1/2))/2) (r := 27/100) (by linarith) (by linarith),
      sq_within (x := (z - 31 / 40 + z) / 2) (r := 9 / 80) (by linarith) (by linarith)]

end Triangle

/-- The third patch vertex is forced when both horizontal coordinates are small. -/
theorem triangle [Patch.Triangle.Cover] : TriangleTest :=
  Triangle.test_of_cover Triangle.Cover.covered

end SquarePacking.CubePacking.Seventeen.Patch
