module

public import SquarePacking.CubePacking.Seventeen.Patch.Triangle.Projection
public import SquarePacking.CubePacking.Seventeen.Patch.Signed

/-! # Three missed points supply a signed orthogonal frame -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle
noncomputable section
open TwentyTwo Nineteen

variable {R : Mat} {j k l : Axis} {x y z : ℝ}

/-- Rows 2 and 1 are the horizontal axes in the order of the first two misses. -/
structure Violations (M : Mat) (u y z : ℝ) : Prop where
  one : 1 / 2 < slab M u (y - 1 / 2) z 0
  two : 1 / 2 < slab M u y (z - 1 / 2) 1
  three : 1 / 2 < slab M u (y - 31 / 40) (z - 31 / 40) 2

theorem no_violations (hc : Covered root) (hr : IsFrame R) {u : ℝ}
    (hu : |u| ≤ 1 - (row R 0).norm₁ / 2) (r : Region (2000 * z) (2000 * y))
    (miss : Violations R u y z) : False := by
  obtain ⟨w, hw⟩ := choose hc (row_sq hr 0)
  have hor := bound hr hw r
  have hv : u * w.dot (row R 0) ≤ (1 - (row R 0).norm₁ / 2) * |w.dot (row R 0)| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hsum : 1000 * w.total < 2000 * u * w.dot (row R 0) + value R w (2000 * z) (2000 * y) := by
    have a := mul_lt_mul_of_pos_left miss.one hw.pos.1
    have b := mul_lt_mul_of_pos_left miss.two hw.pos.2.1
    have c := mul_lt_mul_of_pos_left miss.three hw.pos.2.2
    unfold slab at a b c
    unfold Vec.total value Vec.dot Vec.first Vec.second row
    linarith only [a, b, c]
  unfold capacity at hor
  linarith only [hor, hv, hsum]

theorem impossible (hc : Covered root) (hr : IsFrame R) {u : ℝ} (hu : |u| ≤ margin R 0)
    (r : Region (2000 * z) (2000 * y))
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (hj : 1 / 2 < |slab R u (y - 1 / 2) z j|)
    (hk : 1 / 2 < |slab R u y (z - 1 / 2) k|)
    (hl : 1 / 2 < |slab R u (y - 31 / 40) (z - 31 / 40) l|) : False := by
  obtain ⟨e, he, a⟩ := signed_miss hj
  obtain ⟨f, hf, b⟩ := signed_miss hk
  obtain ⟨g, hg, c⟩ := signed_miss hl
  apply no_violations hc (signed_frame hr hjk hkl hlj he hf hg)
    (by
      have h := signed_width (R := R) 0 hjk hkl hlj he hf hg
      unfold margin at hu
      rw [← h] at hu
      simpa [width, Fin.sum_univ_three, row, Vec.norm₁] using hu) r
  constructor
  · simpa [slab, signed, mul_add, mul_assoc] using a
  · simpa [slab, signed, mul_add, mul_assoc] using b
  · simpa [slab, signed, mul_add, mul_assoc] using c

theorem region (h : Window R x y z) (hu : |x - 1 / 2| ≤ margin R 0)
    (hy : y < 1 / 2) (hs : z ≤ y)
    (hm : ¬ Inside R (x - 1 / 2) (y - 31 / 40) (z - 31 / 40)) : Region (2000 * z) (2000 * y) := by
  have hz := (h.small_pair hy (lt_of_le_of_lt hs hy)).2.2
  have hd : (393 / 1000 : ℝ)^2 < (y - 1 / 2)^2 + z^2 :=
    lt_of_not_ge fun t => h.missZ (inside_disk_393 h.frame hu t)
  have ht : (393 / 1000 : ℝ)^2 < (y - 31 / 40)^2 + (z - 31 / 40)^2 :=
    lt_of_not_ge fun t => hm (inside_disk_393 h.frame hu t)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · by_contra! e
    have a : 0 ≤ 1 / 2 - y := by linarith
    have b : 0 ≤ 1 / 2 - z := by linarith
    have c : 0 ≤ 1 / 200 - (1 / 2 - y) - (1 / 2 - z) := by linarith
    nlinarith only [ht, c, mul_nonneg a c, mul_nonneg b c, mul_nonneg a b]
  · by_contra! e
    have a : 0 ≤ 393 / 1000 - z - 1 / 5 * (1 / 2 - y) := by linarith
    have b : 0 ≤ 1 / 2 - y := by linarith
    have c : 0 ≤ (393 / 1000 + z) / 5 - (1 / 2 - y) := by linarith
    nlinarith only [hd, mul_nonneg a (show 0 ≤ 393 / 1000 + z by linarith), mul_nonneg b c]

end

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
