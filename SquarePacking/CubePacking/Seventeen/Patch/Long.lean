module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Wide
public import SquarePacking.CubePacking.Seventeen.Patch.Signed

/-! # Extending a corner past the three square faces

The transverse offsets of a tile missing all midpoints are bounded by their
margins, with at most one exception. The exceptional offset is at most 1/5.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

private theorem sign_abs (t : ℝ) : ∃ e : ℝ, |e| = 1 ∧ e * t = |t| := by
  rcases le_total 0 t with h | h
  · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos h]⟩

private theorem wide {R : Mat} (hr : IsFrame R) {j k l : Axis} (hjk : j ≠ k) (hkl : k ≠ l)
    (hlj : l ≠ j) (hj : 0 < |R 2 j|) (hk : 0 < |R 2 k|) (hm : margin R 1 ≤ 1 / 5) :
    |R 0 l| / 5 + |R 1 l| * margin R 0 + 83 / 100 * |R 2 j| * |R 2 k| ≤
      (|R 2 j| + |R 2 k|) / 2 := by
  obtain ⟨e, he, ea⟩ := sign_abs (R 2 j)
  obtain ⟨f, hf, fb⟩ := sign_abs (R 2 k)
  obtain ⟨g, hg, gc⟩ := sign_abs (R 2 l)
  have m (i : Axis) : margin (signed R j k l e f g) i = margin R i := by
    rw [margin, margin, signed_width i hjk hkl hlj he hf hg]
  have h := Oblique.wide_bound (signed_frame hr hjk hkl hlj he hf hg)
    (show 0 < e * R 2 j by rwa [ea]) (show 0 < f * R 2 k by rwa [fb])
    (show 0 ≤ g * R 2 l by rw [gc]; exact abs_nonneg _) (by rwa [m])
  rw [m] at h
  simpa [signed, abs_mul, ea, fb, hg] using h

theorem long_chord_hits {R : Mat} (hr : IsFrame R) {u v t : ℝ}
    (hu : |u| ≤ margin R 0) (hv : |v| ≤ 1 / 5) (ht : 0 ≤ t) (ht' : t ≤ 207 / 250) :
    Inside R u v t ∨ Inside R u v (t - 207 / 250) := by
  rcases le_total (1 / 5) (margin R 1) with h | h
  · exact sharp_chord_hits hr hu (hv.trans h) ht ht' sharp_bounds.1
  have hc : Inside R u v 0 := by
    apply inside_disk_393 hr hu
    have hl := abs_le.mp hv
    linarith only [sq_within hl.1 hl.2]
  by_contra! hm
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R u v t j| := by simpa [Inside, slab] using hm.1
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R u v (t - 207 / 250) k| := by simpa [Inside, slab] using hm.2
  have ne : j ≠ k := by
    rintro rfl
    apply distinct_of_between hj hk (slab_gap hr j (by ring_nf; norm_num)) (hc j)
      (sub_nonneg.mpr ht') ht (by linarith)
    unfold slab
    ring
  obtain ⟨l, hkl, hlj⟩ : ∃ l : Axis, k ≠ l ∧ l ≠ j := by
    revert ne
    fin_cases j <;> fin_cases k <;> decide
  have pos (i : Axis) (a : ℝ) (he : 1 / 2 < |slab R u v a i|) : 0 < |R 2 i| := by
    apply abs_pos.mpr
    intro hz
    apply he.not_ge
    simpa [slab, hz] using hc i
  have hi := wide hr ne hkl hlj (pos j t hj) (pos k _ hk) h
  have e := two_misses hr ne hkl hlj ht ht' hc hj hk
  linarith only [e, hi, mul_nonneg (abs_nonneg (R 2 j)) (abs_nonneg (R 2 k)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (R 0 l)),
    mul_le_mul_of_nonneg_left hu (abs_nonneg (R 1 l))]

namespace Window
variable {R : Mat} {x y z : ℝ} (h : Window R x y z)
include h

private theorem extension_right (hx : 1 / 2 ≤ x) (hy : y < 37 / 100)
    (hn : ¬Inside R (x - 1 / 2) (y - 1 / 2) (z - 1 / 5)) :
    Inside R (x - 1 / 2) (y - 1 / 2) (z - 257 / 250) := by
  have t := long_chord_hits h.frame (half_offset h.frame (by linarith) h.wallX)
    (v := y - 1 / 2) (by rw [abs_le]; constructor <;> linarith only [hy, h.lowY])
    (t := z - 1 / 5) (by linarith only [h.lowZ])
    (by linarith only [h.wallZ, (margin_bounds h.frame 2).2])
  rw [show z - 257 / 250 = z - 1 / 5 - 207 / 250 by ring]
  exact t.resolve_left hn

theorem extension (hn : ¬Inside R (x - 1 / 2) (y - 1 / 2) (z - 1 / 5)) :
    Inside R (x - 1 / 2) (y - 1 / 2) (z - 257 / 250) := by
  by_cases b : 37 / 100 ≤ x ∧ 37 / 100 ≤ y
  · have t := sharp_chord_hits h.frame (half_offset h.frame b.1 h.wallX)
      (half_offset h.frame b.2 h.wallY) (t := z - 1 / 5) (by linarith only [h.lowZ])
      (by linarith only [h.wallZ, (margin_bounds h.frame 2).2]) sharp_bounds.1
    rw [show z - 257 / 250 = z - 1 / 5 - 207 / 250 by ring]
    exact t.resolve_left hn
  rcases h.range with ⟨a, c, _⟩ | ⟨a, c⟩ | ⟨a, _⟩ | ⟨c, _⟩
  · exact (b ⟨a, c⟩).elim
  · exact (b ⟨by linarith, by linarith⟩).elim
  · exact h.extension_right a (lt_of_not_ge fun d => b ⟨by linarith, d⟩) hn
  · exact inside_xy.mp (h.xy_swap.extension_right c
      (lt_of_not_ge fun d => b ⟨d, by linarith⟩) (fun he => hn (inside_xy.mp he)))

end Window

end SquarePacking.CubePacking.Seventeen.Patch
