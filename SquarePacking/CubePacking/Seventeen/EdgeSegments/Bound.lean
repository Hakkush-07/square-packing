module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Sound
public import SquarePacking.CubePacking.SideThree.Transverse.Chord

/-! # Bounding the two columns other than the missed face column -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

variable [EdgeSegments.Cover]

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

def total (a b c u v w : ℝ) := |a| * u + |b| * v + |c| * w

variable {u y z : ℝ}

private theorem bound (r : Rotation) (cen : Centre (500 * u) (500 * y) (500 * z))
    (hw : u ≤ 1 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2)
    (hz : z ≤ cap y) (hf : 1 / 2 < total (r.x 0) (r.y 0) (r.z 0) u y z)
    (i : Axis) (hi : i ≠ 0) :
    total (r.x i) (r.y i) (r.z i) u (3 / 5 - y) (z + 93 / 500) ≤ 1 / 2 := by
  obtain ⟨a, b, _, c, _, d, e, f, g⟩ := r.rows
  have h₀ : 0 ≤ r.x 0 := a.symm ▸ mul_nonneg r.cs.right r.ab.left
  have g₀ : 0 ≤ r.y 0 := c.symm ▸ mul_nonneg r.cs.right r.ab.right
  have h₁ : r.x 1 ≤ 0 := by
    rw [b]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg r.ab.left r.cs.left) r.uw.left)) (mul_nonneg r.ab.right r.uw.right))
  have g₂ : r.y 2 ≤ 0 := by
    rw [d]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg r.ab.right r.cs.left) r.uw.right)) (mul_nonneg r.ab.left r.uw.left))
  have hp (j : Axis) : 0 ≤ r.z j := by
    fin_cases j
    · exact e.symm ▸ r.cs.left
    · exact f.symm ▸ mul_nonneg r.cs.right r.uw.left
    · exact g.symm ▸ mul_nonneg r.cs.right r.uw.right
  have hfront : 0 < front r u y := by
    rw [total, abs_of_nonneg h₀, abs_of_nonneg g₀, abs_of_nonneg (hp 0)] at hf
    exact sub_pos.mpr (hf.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hz (hp 0)) _))
  by_contra! he
  rw [total, abs_of_nonneg (hp i)] at he
  have reject (x p : Bool) (ht : ∃ t, check ⟨i,x,p⟩ t root)
      (hx : signOf x * r.x i = |r.x i|) (hy : signOf p * r.y i = |r.y i|) : False := by
    apply exclude r cen hw ht _ hfront
    simp only [endpoint, hx, hy]
    apply sub_pos.mpr
    exact he.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_left hz _) (hp i)) _)
  fin_cases i
  · exact hi rfl
  · rcases le_total 0 (r.y 1) with h | h
    · exact reject false true (EdgeSegments.Cover.checked 0)
        (by simpa [signOf] using (abs_of_nonpos h₁).symm)
        (by simpa [signOf] using (abs_of_nonneg h).symm)
    · exact reject false false (EdgeSegments.Cover.checked 1)
        (by simpa [signOf] using (abs_of_nonpos h₁).symm)
        (by simpa [signOf] using (abs_of_nonpos h).symm)
  · rcases le_total 0 (r.x 2) with h | h
    · exact reject true false (EdgeSegments.Cover.checked 2)
        (by simpa [signOf] using (abs_of_nonneg h).symm)
        (by simpa [signOf] using (abs_of_nonpos g₂).symm)
    · exact reject false false (EdgeSegments.Cover.checked 3)
        (by simpa [signOf] using (abs_of_nonpos h).symm)
        (by simpa [signOf] using (abs_of_nonpos g₂).symm)

def col (R : Mat) (i : Axis) := total (R 0 i) (R 1 i) (R 2 i)

variable {R : Mat} (h : Evidence R u y z) (hz : z ≤ cap y)
include h hz

private theorem normalized (ha : 0 ≤ R 2 0) (hb : 0 ≤ R 2 1) (hc : 0 ≤ R 2 2)
    (hx : 0 < R 0 2) (hm : 0 ≤ R 2 0 * R 0 1 - R 2 1 * R 0 0)
    (hf : 1 / 2 < col R 2 u y z) (j : Axis) (hj : j ≠ 2) :
    col R j u (3 / 5 - y) (z + 93 / 500) ≤ 1 / 2 := by
  have hp : 0 < R 2 0 ^ 2 + R 2 1 ^ 2 := by
    have a := h.frame.col_sq 2
    have b := h.frame.row_sq 2
    rw [Fin.sum_univ_three] at a b
    linarith only [a, b, sq_pos_of_pos hx, sq_nonneg (R 1 2)]
  obtain ⟨r, e, _, rows⟩ := normal h.frame ha hb hp hc hx.le hm
  have eq (i : Axis) (p q t : ℝ) :
      col R (order i) p q t = total (r.x i) (r.y i) (r.z i) p q t := by
    rw [col, rows.x, rows.y, rows.z, total, abs_mul]
    cases e <;> simp [total, signOf]
  have face := hf.trans_eq (eq 0 u y z)
  have wall : u ≤ 1 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2 := by
    rw [← rows.x, ← rows.x, ← rows.x]
    have he : width R 0 = |R 0 (order 0)| + |R 0 (order 1)| + |R 0 (order 2)| :=
      sum_three (by decide) (by decide) (by decide)
    simpa only [margin, he] using h.wall
  obtain ⟨i, hi, rfl⟩ : ∃ i, i ≠ 0 ∧ j = order i := by
    fin_cases j
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact (hj rfl).elim
  rw [eq]
  exact bound r h.centre wall hz face _ hi

private theorem ordered (ha : 0 ≤ R 2 0) (hb : 0 ≤ R 2 1) (hc : 0 ≤ R 2 2)
    (hx : 0 < R 0 2) (hf : 1 / 2 < col R 2 u y z) :
    col R 0 u (3 / 5 - y) (z + 93 / 500) ≤ 1 / 2 := by
  rcases le_total (R 2 1 * R 0 0) (R 2 0 * R 0 1) with he | he
  · exact normalized h hz ha hb hc hx (sub_nonneg.mpr he) hf 0 (by decide)
  have one : |(1 : ℝ)| = 1 := abs_one
  have t := h.signed (j := 1) (k := 0) (l := 2) (by decide) (by decide) (by decide) one one one
  have g := normalized t hz (by simpa [signed]) (by simpa [signed]) (by simpa [signed])
    (by simpa [signed]) (by simpa [signed] using sub_nonneg.mpr he)
    (by simpa [col, signed] using hf) 1 (by decide)
  simpa [col, signed] using g

private theorem positive (ha : 0 ≤ R 2 0) (hb : 0 ≤ R 2 1) (hc : 0 ≤ R 2 2)
    (hx : R 0 2 ≠ 0) (hf : 1 / 2 < col R 2 u y z) :
    col R 0 u (3 / 5 - y) (z + 93 / 500) ≤ 1 / 2 := by
  rcases lt_or_gt_of_ne hx with hn | hn
  · have hi := ordered h.flipped hz ha hb hc (neg_pos.mpr hn)
      (by simpa [col, total, Transverse.flip] using hf)
    simpa [col, total, Transverse.flip] using hi
  exact ordered h hz ha hb hc hn hf

theorem other_column {j l : Axis} (hlj : l ≠ j)
    (hx : R 0 l ≠ 0) (hf : 1 / 2 < col R l u y z) :
    col R j u (3 / 5 - y) (z + 93 / 500) ≤ 1 / 2 := by
  obtain ⟨k, hjk, hkl⟩ := remaining_axis hlj
  have signs (t : ℝ) : ∃ d : ℝ, |d| = 1 ∧ 0 ≤ d * t := by
    rcases le_total 0 t with he | he
    · exact ⟨1, abs_one, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  obtain ⟨a, ha, ea⟩ := signs (R 2 j)
  obtain ⟨b, hb, eb⟩ := signs (R 2 k)
  obtain ⟨c, hc, ec⟩ := signs (R 2 l)
  have hn : c ≠ 0 := abs_ne_zero.mp (by simp [hc])
  have t := positive (h.signed hjk hkl hlj ha hb hc) hz ea eb ec (mul_ne_zero hn hx)
    (by simpa [col, total, signed, abs_mul, hc] using hf)
  simpa [col, total, signed, abs_mul, ha] using t

end

end SquarePacking.CubePacking.Seventeen.EdgeSegments
