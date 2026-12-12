module

public import SquarePacking.CubePacking.Geometry.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projection estimates near a diagonal of a marked face -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Eleven

open SquarePacking.CubePacking.TwentyTwo

namespace Near

variable {R : Mat} {j : Axis}

/-- Choose the endpoint on the same side of the origin. -/
theorem endpoint {v g : ℝ} (hv : |v| ≤ g) :
    ∃ t : ℝ, |t| = g ∧ |v - t| = g - |v| := by
  have hg := (abs_nonneg _).trans hv
  obtain ⟨hl, hr⟩ := abs_le.mp hv
  rcases le_total 0 v with h | h
  · exact ⟨g, abs_of_nonneg hg, by rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonneg h]; ring⟩
  · refine ⟨-g, by rw [abs_neg, abs_of_nonneg hg], ?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ v - -g), abs_of_nonpos h]
    ring

theorem sq_le {v r : ℝ} (h : |v| ≤ r) : v ^ 2 ≤ r ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem small_component (hr : IsFrame R) (hn : 0.9987 < |R 1 j|) {k : Axis} (hk : k ≠ j) :
    |R 1 k| ≤ 0.051 := by
  obtain ⟨l, hl, he⟩ := remaining_axis hk
  have h := hr.row_sq 1
  rw [sum_three hk hl he] at h
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.9987) hn.le 2
  rw [sq_abs] at hsq
  linarith only [hsq, h, sq_nonneg (R 1 l)]

theorem projection {a b x u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : R 0 j ^ 2 + R 2 j ^ 2 ≤ a ^ 2) (hv : x ^ 2 + v ^ 2 ≤ b ^ 2) :
    |slab R x u v j| ≤ a * b + |R 1 j| * |u| := by
  have hc : |R 0 j * x + R 2 j * v| ≤ a * b := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp
    rw [sq_abs, mul_pow]
    nlinarith only [sq_nonneg (R 0 j * v - R 2 j * x),
      mul_le_mul hn hv (by positivity) (sq_nonneg _)]
  unfold slab
  rw [add_right_comm, ← abs_mul]
  exact (abs_add_le ..).trans (add_le_add hc le_rfl)

theorem axis_bound (hr : IsFrame R) (hn : 0.9987 < |R 1 j|) {x u v : ℝ}
    (hu : |u| ≤ 0.296) (hv : x ^ 2 + v ^ 2 ≤ 1) :
    |slab R x u v j| ≤ 1 / 2 := by
  have h := hr.col_sq j
  rw [Fin.sum_univ_three] at h
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.9987) hn.le 2
  rw [sq_abs] at hsq
  have hc := projection (R := R) (j := j) (u := u) (by norm_num : (0 : ℝ) ≤ 0.051)
    zero_le_one (by linarith only [h, hsq]) (by simpa using hv)
  linarith only [hc, mul_le_mul (hr.entry_le 1 j) hu (abs_nonneg _) zero_le_one]

/-- Test a short axial displacement with a transverse disk. -/
theorem tube (hr : IsFrame R) (hn : 0.9987 < |R 1 j|) {x u v r : ℝ}
    (hu : |u| ≤ 0.296) (hv : x ^ 2 + v ^ 2 ≤ r ^ 2)
    (hr₀ : 0 ≤ r) (h : r + 0.051 * |u| ≤ 1 / 2) :
    Inside R x u v := by
  intro k
  by_cases hk : k = j
  · subst k
    apply axis_bound hr hn hu
    have h1 : r ≤ 1 := by linarith only [h, abs_nonneg u]
    exact hv.trans (by simpa using pow_le_pow_left₀ hr₀ h1 2)
  · have hc := hr.col_sq k
    rw [Fin.sum_univ_three] at hc
    have hb := projection (R := R) (j := k) (u := u) zero_le_one hr₀
      (by linarith only [hc, sq_nonneg (R 1 k)]) hv
    exact hb.trans (by linarith only [h,
      mul_le_mul_of_nonneg_right (small_component hr hn hk) (abs_nonneg u)])

end Near
end SquarePacking.Piercing.Eleven
