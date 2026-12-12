module

public import SquarePacking.Piercing.Planar.Pairs

/-! # Planar lower bounds in higher dimensions

Place a grid of disjoint unit cubes in the first d − 2 coordinates.
Above each cube the marks must project to a planar piercing set.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking Real

variable {d : ℕ} {L : ℝ}

theorem product_grid (hd : 2 ≤ d) (hL : 1 < L) :
    (⌈L⌉₊ - 1) ^ (d - 2) * closedNumber 2 L ≤ closedNumber d L := by
  let k := ⌈L⌉₊ - 1
  have hk : (k : ℝ) < L := by
    have hc : 1 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by simpa using hL)
    unfold k
    rw [Nat.cast_sub hc.le, Nat.cast_one]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (zero_lt_one.trans hL).le)
  obtain ⟨hx, ⟨P⟩⟩ := integer_mem_feasibleSides (d := d - 2) (k := k) le_rfl
  obtain ⟨S, hit, hc⟩ := closedNumber_attained (d - 2 + 2) L
  have h := product_lower_closed P hx hk (fun _ ht => IsUnavoidable.bound ht) S hit
  exact (h.trans_eq hc).trans_eq (by rw [Nat.sub_add_cancel hd])

/-- The planar density estimate loses a boundary layer only in the last two coordinates. -/
theorem product_lower (hd : 2 ≤ d) (hL : 1 < L) :
    ((⌈L⌉₊ - 1 : ℕ) : ℝ) ^ (d - 2) * density 2 * (max (L - √2) 0) ^ 2 ≤
      (closedNumber d L : ℝ) := by
  have h := density_le_closedNumber 2 hL.le
  rw [Nat.cast_ofNat] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  exact_mod_cast product_grid hd hL

end SquarePacking.Piercing.Planar
