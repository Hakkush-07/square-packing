module

public import SquarePacking.CubePacking.Geometry.FourPoints
import SquarePacking.CubePacking.Geometry.DiskBounds
public import SquarePacking.Piercing.Eleven.Wall

/-! # Four misses with one outer coordinate

At spacing 0.708 a diagonal is slightly longer than one. The wall inequality
rules out repeated slab violations along an edge, leaving a diagonal whose
ends violate the same slab on opposite sides.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Eleven

theorem outer_opposite {R : Mat} (hr : IsFrame R) {u p q : ℝ}
    (hu : 0 ≤ u) (hud : u ≤ margin R 0)
    (hp : 0 ≤ p) (hph : p ≤ 0.354) (hq : 0 ≤ q) (hqh : q ≤ 0.354)
    (h₁ : ¬Inside R u p q) (h₂ : ¬Inside R u (p - 0.708) q)
    (h₃ : ¬Inside R u p (q - 0.708)) (h₄ : ¬Inside R u (p - 0.708) (q - 0.708)) :
    ∃ j : Axis, (1 / 2 < |slab R u p q j| ∧ 1 / 2 < |slab R u (p - 0.708) (q - 0.708) j| ∧
        1 < |slab R u p q j - slab R u (p - 0.708) (q - 0.708) j|) ∨
      (1 / 2 < |slab R u (p - 0.708) q j| ∧ 1 / 2 < |slab R u p (q - 0.708) j| ∧
        1 < |slab R u (p - 0.708) q j - slab R u p (q - 0.708) j|) := by
  have wall : WallEstimate 0.708 := by
    intro R hr j k l hjk hkl hlj
    exact wall_bound_708 hr hjk hkl hlj
  refine diagonal_gap_of_four_misses (by norm_num) (by norm_num) wall hr hu hud
    hp (by linarith only [hph]) hq (by linarith only [hqh]) ?_ h₁ h₂ h₃ h₄
  intro v w hvw
  apply CubePacking.Nineteen.inside_disk_393 hr (by rwa [abs_of_nonneg hu])
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg v) (abs_nonneg w)) hvw 2
  nlinarith only [hh, sq_abs v, sq_abs w, mul_nonneg (abs_nonneg v) (abs_nonneg w)]

end SquarePacking.Piercing.Eleven
