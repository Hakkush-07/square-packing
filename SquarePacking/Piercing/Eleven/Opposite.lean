module

public import SquarePacking.Piercing.Eleven.Near.Projection

/-! # Opposite violations force a nearly diagonal direction

Use the endpoint on the same side as U. Its axial offset is g − |U|, so a
miss there bounds |U| directly by the transverse projection error plus g − 1/2.
-/

@[expose] public section
noncomputable section
open SquarePacking.CubePacking.TwentyTwo
namespace SquarePacking.Piercing.Eleven

/-- Two opposite vertices of a marked face violate opposite bounds on one
intrinsic axis. The allowable diagonal displacement depends on the distance
to the face, which can be larger for a centre inside the grid. -/
theorem opposite_bounds {R : Mat} (hr : IsFrame R) {x U V g : ℝ}
    (hg : 0.5 < g) (hg' : g < 0.50064) (huv : U ^ 2 + V ^ 2 ≤ g ^ 2) (j : Axis)
    (ha : 1 / 2 < |slab R x (U + g) V j|) (hb : 1 / 2 < |slab R x (U - g) V j|)
    (hd : 1 < |slab R x (U + g) V j - slab R x (U - g) V j|) :
    0.9987 < |R 1 j| ∧ (|x| ≤ 0.708 → |U| < 0.045) ∧ (|x| ≤ 0.5 → |U| < 0.037) := by
  have hg₀ : 0 ≤ g := by linarith only [hg]
  have hn : 0.9987 < |R 1 j| := by
    rw [show slab R x (U + g) V j - slab R x (U - g) V j = R 1 j * (2 * g) by
      unfold slab; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * g)] at hd
    linarith only [hd, mul_le_mul_of_nonneg_left hg'.le (abs_nonneg (R 1 j))]
  have transverse : R 0 j ^ 2 + R 2 j ^ 2 ≤ 0.051 ^ 2 := by
    have hc := hr.col_sq j
    rw [Fin.sum_univ_three] at hc
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.9987) hn.le 2
    rw [sq_abs] at hs
    linarith only [hs, hc]
  have hu : |U| ≤ g := by
    apply (sq_le_sq₀ (abs_nonneg _) hg₀).mp
    rw [sq_abs]
    linarith only [huv, sq_nonneg V]
  obtain ⟨t, ht, ht'⟩ := Near.endpoint hu
  have miss : 1 / 2 < |slab R x (U - t) V j| := by
    rcases (abs_eq hg₀).mp ht with h | h
    · rwa [h]
    · rwa [h, sub_neg_eq_add]
  have bound {r : ℝ} (hr₀ : 0 ≤ r) (hv : x ^ 2 + V ^ 2 ≤ r ^ 2) :
      |U| < 0.051 * r + 0.00064 := by
    have hp := Near.projection (u := U - t) (by norm_num : (0 : ℝ) ≤ 0.051) hr₀
      transverse hv
    linarith only [miss, hp, ht', hg', mul_le_mul_of_nonneg_right (hr.entry_le 1 j)
      (abs_nonneg (U - t))]
  have hv : V ^ 2 ≤ 0.50064 ^ 2 := by
    linarith only [huv, sq_nonneg U, pow_le_pow_left₀ hg₀ hg'.le 2]
  refine ⟨hn, ?_, ?_⟩
  · intro hx
    have ht := bound (by norm_num : (0 : ℝ) ≤ 0.868) (by linarith only [Near.sq_le hx, hv])
    linarith only [ht]
  · intro hx
    have ht := bound (by norm_num : (0 : ℝ) ≤ 0.708) (by linarith only [Near.sq_le hx, hv])
    linarith only [ht]

end SquarePacking.Piercing.Eleven
