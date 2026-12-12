module

public import SquarePacking.CubePacking.Seventeen.Transverse.Evidence

/-! # A unit vertical chord through every probe of a split corner -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
open Patch Nineteen

variable {R : Mat} {u y z p q : ℝ} {j k l : Axis} {a b c : ℝ}

theorem Miss.signed (h : Miss R u y z) (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1) :
    Miss (Patch.signed R j k l a b c) u y z := by
  obtain ⟨i, hi⟩ := h
  have all : ∀ i j k l : Axis, j ≠ k → k ≠ l → l ≠ j → i = j ∨ i = k ∨ i = l := by decide
  have scale (t : ℝ) (ht : |t| = 1) :
      1 / 2 < |t * R 0 i * u + t * R 1 i * y| + |t * R 2 i| * z := by
    rw [mul_assoc, mul_assoc, ← mul_add, abs_mul, abs_mul, ht, one_mul, one_mul]
    exact hi
  rcases all i j k l hjk hkl hlj with rfl | rfl | rfl
  · exact ⟨0, scale _ ha⟩
  · exact ⟨1, scale _ hb⟩
  · exact ⟨2, scale _ hc⟩

def flip (R : Mat) : Mat := fun i j => if i = 2 then R i j else -R i j

theorem Miss.flip (h : Miss R u y z) : Miss (Transverse.flip R) u y z := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  change 1 / 2 < |-R 0 i * u + -R 1 i * y| + |R 2 i| * z
  rwa [neg_mul, neg_mul, ← neg_add, abs_neg]

namespace Evidence

variable (h : Evidence R u y z)
include h

theorem signed (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1) :
    Evidence (Patch.signed R j k l a b c) u y z := by
  refine ⟨signed_frame h.frame hjk hkl hlj ha hb hc, h.centre, ?_,
    h.face.signed hjk hkl hlj ha hb hc, h.shift.signed hjk hkl hlj ha hb hc⟩
  rw [margin, signed_width 0 hjk hkl hlj ha hb hc]
  exact h.wall

theorem flipped : Evidence (flip R) u y z := by
  refine ⟨frame_of_rows ?_, h.centre, ?_, h.face.flip, h.shift.flip⟩
  · intro i k
    have t := h.frame.rows i k
    by_cases hi : i = 2 <;> by_cases hk : k = 2
    · simpa [flip, hi, hk] using t
    · simpa [flip, hi, hk, Ne.symm hk, Finset.sum_neg_distrib] using t
    · simpa [flip, hi, hk, Finset.sum_neg_distrib] using t
    · simpa [flip, hi, hk] using t
  · simpa [margin, width, flip] using h.wall

variable (hp : p ∈ Set.Icc (0 : ℝ) (2 / 25)) (hq : q ∈ Set.Icc (0 : ℝ) (2 / 25))
include hp hq

private theorem ordered_bound (ha : 0 < R 2 0) (hb : 0 < R 2 1)
    (hc : 0 ≤ R 2 2) (hx : 0 ≤ R 0 2) :
    |R 1 2 * (u - p) - R 0 2 * (y - 1 / 2 - q)| ≤ (R 2 0 + R 2 1) / 2 - R 2 0 * R 2 1 := by
  rcases le_total (R 2 1 * R 0 0) (R 2 0 * R 0 1) with he | he
  · exact h.normal_bound ha hb hc hx (sub_nonneg.mpr he) hp hq
  have one : |(1 : ℝ)| = 1 := abs_one
  have t := h.signed (j := 1) (k := 0) (l := 2) (by decide) (by decide) (by decide) one one one
  have g := t.normal_bound (by simpa [Patch.signed]) (by simpa [Patch.signed])
    (by simpa [Patch.signed]) (by simpa [Patch.signed])
    (by simpa [Patch.signed] using sub_nonneg.mpr he) hp hq
  simpa [Patch.signed, add_comm (R 2 1), mul_comm (R 2 1) (R 2 0)] using g

private theorem positive_bound (ha : 0 < R 2 0) (hb : 0 < R 2 1) (hc : 0 ≤ R 2 2) :
    |R 1 2 * (u - p) - R 0 2 * (y - 1 / 2 - q)| ≤ (R 2 0 + R 2 1) / 2 - R 2 0 * R 2 1 := by
  rcases le_total 0 (R 0 2) with hx | hx
  · exact h.ordered_bound hp hq ha hb hc hx
  have g := h.flipped.ordered_bound hp hq ha hb hc (neg_nonneg.mpr hx)
  change |-R 1 2 * (u - p) - -R 0 2 * (y - 1 / 2 - q)| ≤ (R 2 0 + R 2 1) / 2 - R 2 0 * R 2 1 at g
  rwa [neg_mul, neg_mul, neg_sub_neg, abs_sub_comm] at g

private theorem general_bound (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j)
    (hj : 0 < |R 2 j|) (hk : 0 < |R 2 k|) :
    |R 1 l * (u - p) - R 0 l * (y - 1 / 2 - q)| ≤ (|R 2 j| + |R 2 k|) / 2 - |R 2 j| * |R 2 k| := by
  have signs (t : ℝ) : ∃ d : ℝ, |d| = 1 ∧ d * t = |t| := by
    rcases le_total 0 t with he | he
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg he]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos he]⟩
  obtain ⟨a, ha, ea⟩ := signs (R 2 j)
  obtain ⟨b, hb, eb⟩ := signs (R 2 k)
  obtain ⟨c, hc, ec⟩ := signs (R 2 l)
  have g := (h.signed hjk hkl hlj ha hb hc).positive_bound hp hq
    (show 0 < a * R 2 j by rwa [ea]) (show 0 < b * R 2 k by rwa [eb])
    (show 0 ≤ c * R 2 l by rw [ec]; exact abs_nonneg _)
  simpa [Patch.signed, ea, eb, mul_assoc, ← mul_sub, abs_mul, hc] using g

theorem hits {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Inside R (u - p) (y - 1 / 2 - q) t ∨ Inside R (u - p) (y - 1 / 2 - q) (t - 1) := by
  have a : |u - p| ≤ margin R 0 := by
    rw [abs_le]
    constructor <;> linarith only [h.centre.first.1, h.wall, hp.1, hp.2, h.frame.margin_nonneg 0]
  have b : (y - 1 / 2 - q) ^ 2 ≤ (6 / 25 : ℝ) ^ 2 := by
    apply sq_within <;> linarith only [h.centre.second.1, h.centre.second.2, hq.1, hq.2]
  have m : Inside R (u - p) (y - 1 / 2 - q) 0 := inside_disk_393 h.frame a (by linarith)
  by_contra! hn
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R (u - p) (y - 1 / 2 - q) t j| := by
    simpa [Inside, slab] using hn.1
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R (u - p) (y - 1 / 2 - q) (t - 1) k| := by
    simpa [Inside, slab] using hn.2
  have ne : j ≠ k := by
    rintro rfl
    apply distinct_of_between hj hk (slab_gap h.frame j (by ring_nf; norm_num)) (m j)
      (sub_nonneg.mpr ht') ht (by linarith)
    unfold slab
    ring
  obtain ⟨l, hkl, hlj⟩ : ∃ l : Axis, k ≠ l ∧ l ≠ j := by
    revert ne
    fin_cases j <;> fin_cases k <;> decide
  have pos (i : Axis) (a : ℝ) (he : 1/2 < |slab R (u-p) (y-1/2-q) a i|) : 0 < |R 2 i| := by
    apply abs_pos.mpr
    intro hz
    apply he.not_ge
    simpa [slab, hz] using m i
  have g := h.general_bound hp hq ne hkl hlj (pos _ _ hj) (pos _ _ hk)
  exact (two_misses_signed h.frame ne hkl hlj ht ht' m hj hk).not_ge (by simpa using g)

end Evidence
end

end SquarePacking.CubePacking.Seventeen.Transverse
