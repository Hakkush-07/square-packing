module

public import SquarePacking.Piercing.Planar.Triangle.Bounds
public import SquarePacking.Piercing.Planar.Triangle.Large
public import SquarePacking.Piercing.Planar.Triangle.Minorants
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A strict score gap above the isosceles area

Every edge eligible for a charge has positive charge in this range.
This offsets the overlap loss on the first two sides. The longest side
contributes its charge to the comparison with the isosceles triangle.
-/

@[expose] public section
noncomputable section

open Real
namespace SquarePacking.Piercing.Planar

theorem positive_le_H {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.44) : positiveThreshold x ≤ H x := by
  have hi : x ≤ 1 := by linarith only [hx']
  apply le_of_sq_le_sq _ (H_pos hx hi).le
  rw [H_sq hx hi, positiveThreshold]
  linarith only [hx', mul_nonneg hx (sub_nonneg.mpr hx')]

theorem H_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : H x ≤ H y := by
  apply le_of_sq_le_sq _ (H_pos (hx.trans h) hy).le
  rw [H_sq hx (h.trans hy), H_sq (hx.trans h) hy]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith only [h, hy] : 0 ≤ 2 - x - y)]

private def activeCharge (t : ℝ) := if 1 < t ∧ t ≤ 1.2 then (1 : ℝ) / 80 else 0

private theorem large_charge {a b t A c : ℝ} (ht : t ≤ c) (hc : c ^ 2 - 1 ≤ 1)
    (hA : 0 < A) (hh : Heron a b t A) (large : H (c ^ 2 - 1) < A) :
    charge t (sideHeight t a b A) = activeCharge t := by
  by_cases h : 1 < t ∧ t ≤ 1.2
  · have ht₀ := zero_le_one.trans h.1.le
    have lo : 0 ≤ t ^ 2 - 1 := by linarith only [pow_le_pow_left₀ zero_le_one h.1.le 2]
    have hi : t ^ 2 - 1 ≤ 0.44 := by linarith only [pow_le_pow_left₀ ht₀ h.2 2]
    have step : t ^ 2 - 1 ≤ c ^ 2 - 1 := sub_le_sub_right (pow_le_pow_left₀ ht₀ ht 2) 1
    rw [activeCharge, ite_eq_left h]
    exact charge_eq_of_heron h.1 h.2 hA hh
      ((positive_le_H lo hi).trans ((H_mono lo step hc).trans large.le))
  · simp [activeCharge, charge, h]

/-- The gain in overlap from a short edge is reserved for the area comparison. -/
private theorem side_budget (t : ℝ) :
    g 1 + (if t < 1 then g t - g 1 else 0) ≤ g t + max (t - 1) 0 / 4 + activeCharge t := by
  rcases lt_trichotomy t 1 with h | h | h
  · rw [ite_eq_left h, max_eq_right (sub_nonpos.mpr h.le), activeCharge,
      ite_eq_right (fun ht => h.not_ge ht.1.le)]
    linarith
  · subst t
    norm_num [activeCharge]
  · rw [ite_eq_right h.not_gt, max_eq_left (sub_nonneg.mpr h.le), activeCharge]
    by_cases hi : t ≤ 1.2
    · rw [ite_eq_left ⟨h, hi⟩]
      linarith only [g_charge_gap h hi]
    · rw [ite_eq_right (fun ht => hi ht.2)]
      have hg : g 1 < 0.05 := by
        rw [g_one, sub_lt_comm, lt_div_iff₀ pi_pos]
        linarith only [pi_lt_d4]
      linarith only [hg, g_nonneg t, hi]

namespace Face

/-- The active charge of the longest edge recovers the gap up to x = 0.44.
For larger x the stronger isosceles estimate suffices on its own. -/
theorem large_score (T : Face) (hc : 1 < T.c) (ha : H (T.c ^ 2 - 1) < T.A)
    (hb : 0.555 < upperBranch (T.c ^ 2 - 1) (H (T.c ^ 2 - 1)))
    (hb' : 0.44 ≤ T.c ^ 2 - 1 → 0.567 < upperBranch (T.c ^ 2 - 1) (H (T.c ^ 2 - 1))) :
    1 - √3 / 4 < T.score := by
  obtain ⟨hx, hx'⟩ := T.long_parameter hc
  have gap : 1 - √3 / 4 < upperBranch (T.c ^ 2 - 1) (H (T.c ^ 2 - 1)) + activeCharge T.c := by
    have root : 1.732 < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
    unfold activeCharge
    by_cases h : T.c ≤ 1.2
    · rw [ite_eq_left ⟨hc, h⟩]
      linarith only [root, hb]
    · rw [ite_eq_right (fun ht => h ht.2)]
      have lo : 0.44 ≤ T.c ^ 2 - 1 := by
        linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.2) (le_of_not_ge h) 2]
      linarith only [root, hb' lo]
  rw [upperBranch, B_at_H hx hx', G, add_sub_cancel, sqrt_sq T.c_nonneg] at gap
  have area := large_comparison T.nonneg T.ab T.bc hc T.c_le T.pos T.heron ha
  have pay := side_budget T.b
  have b := one_lt_b_of_large T.nonneg T.ab T.bc hc T.c_le T.heron ha
  rw [ite_eq_right b.not_gt] at pay
  unfold J at area
  rw [score, S, correction, triangleCharge,
    large_charge (T.ab.trans T.bc) hx' T.pos T.heron.rotate ha,
    large_charge T.bc hx' T.pos T.heron.swap_last ha,
    large_charge le_rfl hx' T.pos T.heron ha]
  linarith only [gap, area, side_budget T.a, pay, T.f_le_F]

end Face
end SquarePacking.Piercing.Planar
