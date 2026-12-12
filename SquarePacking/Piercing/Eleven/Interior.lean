module

public import SquarePacking.CubePacking.Geometry.Sections

/-! # Two missed vertices in the interior of the eleven-point construction

Measure the centre from a nearest vertex, reflecting the grid so that all three
offsets lie between zero and 0.354. The pair of misses either involves this
nearest vertex or involves two of its axial neighbours.
-/

@[expose] public section
noncomputable section
open SquarePacking.CubePacking.TwentyTwo
namespace SquarePacking.Piercing.Eleven

/-- Both ends of an edge violate the same intrinsic constraint. The edge
length prevents opposite signs. Its projection at x = 0 forces both remaining
coordinates to be near the upper endpoint and the normal to be near a diagonal. -/
theorem axial_same {R : Mat} (hr : IsFrame R) {x y z : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ 0.354) (hy : 0 ≤ y) (hY : y ≤ 0.354)
    (hz : 0 ≤ z) (hZ : z ≤ 0.354) (i : Axis)
    (h₁ : 1 / 2 < |slab R x y z i|) (h₂ : 1 / 2 < |slab R (x - 0.708) y z i|) :
    0.5 < 0.354 * |R 1 i + R 2 i| ∧ 0.353 < y ∧ 0.353 < z := by
  have hd : |slab R x y z i - slab R (x - 0.708) y z i| ≤ 1 := by
    rw [abs_le]
    unfold slab
    constructor <;> linarith only [abs_le.mp (hr.entry_le 0 i)]
  have hp : 1 / 2 < |R 1 i * y + R 2 i * z| := by
    by_contra! h
    apply distinct_of_between h₁ h₂ hd h (show 0 ≤ 0.708 - x by linarith only [hX])
      hx (by norm_num)
    unfold slab
    ring
  have far : 1 / 4 < y ^ 2 + z ^ 2 := by
    by_contra! h
    apply hp.not_ge
    simpa using inside_ball hr (u := 0) (v := y) (w := z) (by linarith only [h]) i
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he, him⟩ := signed_miss hp
    have unit (j : Axis) : e * R j i ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul, he, one_mul]
      exact hr.entry_le j i
    have posY : 0 ≤ e * R 1 i := by
      by_contra! h
      linarith only [him, mul_nonpos_of_nonpos_of_nonneg h.le hy,
        mul_le_mul_of_nonneg_right (unit 2) hz, hZ]
    have posZ : 0 ≤ e * R 2 i := by
      by_contra! h
      linarith only [him, mul_nonpos_of_nonpos_of_nonneg h.le hz,
        mul_le_mul_of_nonneg_right (unit 1) hy, hY]
    have upper : e * (R 1 i + R 2 i) ≤ |R 1 i + R 2 i| := by
      simpa only [abs_mul, he, one_mul] using le_abs_self (e * (R 1 i + R 2 i))
    linarith only [him, upper, mul_le_mul_of_nonneg_left hY posY, mul_le_mul_of_nonneg_left hZ posZ]
  · by_contra! h
    linarith only [far, pow_le_pow_left₀ hy h 2, pow_le_pow_left₀ hz hZ 2]
  · by_contra! h
    linarith only [far, pow_le_pow_left₀ hy hY 2, pow_le_pow_left₀ hz h 2]

/-- If the nearest vertex and the midpoint of two neighbours are both outside
the inscribed ball, each varying coordinate is close to one of its endpoints. -/
private theorem near_end {x y z : ℝ}
    (hy : 0 ≤ y) (hY : y ≤ 0.354) (hz : 0 ≤ z) (hZ : z ≤ 0.354)
    (far : 1 / 4 < x ^ 2 + y ^ 2 + z ^ 2)
    (mid : 1 / 4 < (x - 0.354) ^ 2 + (y - 0.354) ^ 2 + z ^ 2) :
    x ≤ 0.01 ∨ 0.344 ≤ x := by
  by_contra! h
  linarith only [far, mid, mul_nonneg hy (sub_nonneg.mpr hY), pow_le_pow_left₀ hz hZ 2,
    mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2.le)]

/-- Two neighbouring vertices miss on the same side of one slab. Their
midpoint also misses, so the centre must be close to a face centre. -/
theorem neighbors_same {R : Mat} (hr : IsFrame R) {x y z : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ 0.354) (hy : 0 ≤ y) (hY : y ≤ 0.354)
    (hz : 0 ≤ z) (hZ : z ≤ 0.354) (miss : ¬ Inside R x y z) (i : Axis)
    (h : 1 < |slab R (x - 0.708) y z i + slab R x (y - 0.708) z i|) :
    (x ≤ 0.01 ∧ 0.344 ≤ y ∧ 0.344 ≤ z) ∨ (y ≤ 0.01 ∧ 0.344 ≤ x ∧ 0.344 ≤ z) := by
  have far : 1 / 4 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_not_ge fun hd => miss (inside_ball hr hd)
  have mid : 1 / 4 < (x - 0.354) ^ 2 + (y - 0.354) ^ 2 + z ^ 2 := by
    by_contra! hd
    have hb := abs_le.mp (inside_ball hr hd i)
    apply h.not_ge
    rw [abs_le]
    unfold slab
    constructor <;> linarith only [hb.1, hb.2]
  have zlo : 0.344 ≤ z := by
    by_contra! h'
    linarith only [far, mid, mul_nonneg hx (sub_nonneg.mpr hX),
      mul_nonneg hy (sub_nonneg.mpr hY), pow_le_pow_left₀ hz h'.le 2]
  have xx := near_end hy hY hz hZ far mid
  have yy := near_end hx hX hz hZ (x := y) (by linarith only [far]) (by linarith only [mid])
  rcases xx with xlo | xhi <;> rcases yy with ylo | yhi
  · linarith only [far, pow_le_pow_left₀ hx xlo 2, pow_le_pow_left₀ hy ylo 2,
      pow_le_pow_left₀ hz hZ 2]
  · exact Or.inl ⟨xlo, yhi, zlo⟩
  · exact Or.inr ⟨ylo, xhi, zlo⟩
  · linarith only [mid, mul_nonneg (sub_nonneg.mpr xhi) (sub_nonneg.mpr hX),
      mul_nonneg (sub_nonneg.mpr yhi) (sub_nonneg.mpr hY), hX, hY, xhi, yhi,
      pow_le_pow_left₀ hz hZ 2]

end SquarePacking.Piercing.Eleven
