module

public import SquarePacking.SquareCovering.Construction.Reset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering the two trapezoidal ends of a band -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

namespace Scale

variable (s : Scale)

def trapezoid (w H : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ w + s.z * y ∧ 0 ≤ y ∧ y ≤ H

/-- Below the first sloping cut, use a column for each integer interval.
Its triangular contribution cancels the subtraction in `charge`. -/
theorem initial {t : ℝ} (ht : 0 ≤ t) :
    Build s.angles (s.N * t + s.p * (s.N : ℝ) ^ 2 / 2 + 2 * s.N)
      (fun x y => 0 ≤ x ∧ x ≤ s.W + s.z * (y - t) ∧ 0 ≤ y ∧ y ≤ t + s.p * x) := by
  let U (i : ℕ) : Region := fun x y =>
    i ≤ x ∧ x ≤ i + 1 ∧ 0 ≤ y ∧ y ≤ 0 + (t + s.p * (i + 1))
  have col (i : ℕ) (_ : i < s.N) : Build s.angles (t + s.p + 1 + s.p * i) (U i) := by
    have pos : 0 ≤ t + s.p * (i + 1) := add_nonneg ht (mul_nonneg s.hp.le (by positivity))
    exact (Build.column s.upright i 0 pos).mono (le_of_eq (by ring)) (fun _ _ p => p)
  refine (Build.layers s.N (t + s.p + 1) s.p U col).mono ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right s.p_small (Nat.cast_nonneg s.N), s.large]
  rintro x y ⟨hx, right, bot, top⟩
  have lim := s.wall right (by linarith only [top, s.RN, s.large])
  have prod : s.z * x ≤ 2 := (mul_le_mul_of_nonneg_left
    (show x ≤ s.N + 6 by linarith only [lim]) s.hz.le).trans s.zN'
  have endx : x ≤ s.N := by
    unfold W at right
    linarith only [right, mul_le_mul_of_nonneg_left top s.hz.le,
      mul_le_mul_of_nonneg_left prod s.hp.le, s.hr, s.p_small]
  obtain ⟨i, il, ir⟩ := grid_interval s.hN (x := x) ⟨hx, endx⟩
  exact ⟨i.val, i.isLt, il, ir, bot, by
    linarith only [top, mul_le_mul_of_nonneg_left ir s.hp.le]⟩

private theorem short_end {w H : ℝ} (lo : s.W ≤ w) (hi : w ≤ s.W + 2)
    (hh : 0 ≤ H) (short : H ≤ 4 * s.N) :
    Build s.angles (w * H + s.z * H ^ 2 / 2 + 100 * s.N + 10 * s.r * H) (s.trapezoid w H) := by
  have c := Build.upright s.upright (w := s.N + 6) (h := ⌊H⌋₊ + 1) (by omega) (by omega)
  refine c.mono ?_ ?_
  · push_cast
    unfold W at lo
    linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le hh)
      (show (0 : ℝ) ≤ s.N + 6 by positivity), mul_le_mul_of_nonneg_right lo hh, short,
      s.large, mul_nonneg s.hz.le (sq_nonneg H), mul_nonneg s.hr.le hh, Nat.floor_le hh]
  rintro x y ⟨hx, right, bot, top⟩
  simp only [box, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨⟨hx, by linarith only [right, hi, s.WN, s.zN,
    mul_le_mul_of_nonneg_left (top.trans short) s.hz.le]⟩, bot,
    top.trans (Nat.lt_floor_add_one H).le⟩

/-- Make the first cut at the height where removing two columns leaves
width `W`. This works for every fractional remainder in a band. -/
theorem end_cost {w H : ℝ} (lo : s.W ≤ w) (hi : w ≤ s.W + 2) (hh : 0 ≤ H) :
    Build s.angles (w * H + s.z * H ^ 2 / 2 + 100 * s.N + 10 * s.r * H) (s.trapezoid w H) := by
  rcases le_or_gt H (4 * s.N) with short | tall
  · exact s.short_end lo hi hh short
  let t := (s.W + 2 - w) / s.z
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) s.hz.le
  have fit : s.z * t = s.W + 2 - w := mul_div_cancel₀ _ s.hz.ne'
  have tmax : t ≤ 2 * s.R := by
    apply le_of_mul_le_mul_left _ s.hz
    linarith only [s.reset, fit, lo]
  have rem : (s.N : ℝ) ≤ H - t := by linarith only [tmax, s.NR, s.large, tall]
  have a := (Build.two s.upright hh).union ((s.initial ht).move 2 0)
  refine (a.union ((s.core_cost rem).move 2 t)).mono ?_ ?_
  · have err : s.N * t - s.W * t ≤ 2 * t := by
      unfold W
      linarith only [ht, mul_le_mul_of_nonneg_right s.small ht]
    have quad := mul_le_mul_of_nonneg_right
      (show s.z * t ≤ 2 by linarith only [fit, lo]) ht
    unfold charge
    linarith only [congrArg (· * H) fit, quad, err, tmax, s.NR, s.large,
      mul_nonneg s.hr.le ht]
  rintro x y ⟨hx, right, bot, top⟩
  rcases le_total x 2 with left | rest
  · exact Or.inl (Or.inl ⟨⟨hx, left⟩, bot, top⟩)
  have wall' : x - 2 ≤ s.W + s.z * (y - t) := by linarith only [right, fit]
  rcases le_total y (t + s.p * (x - 2)) with first | later
  · exact Or.inl (Or.inr ⟨sub_nonneg.mpr rest, by simpa only [sub_zero] using wall',
      by simpa only [sub_zero] using bot, by simpa only [sub_zero] using first⟩)
  · exact Or.inr ⟨sub_nonneg.mpr rest, wall', by linarith only [later],
      by linarith only [top]⟩

end Scale

end SquarePacking.SquareCovering.Construction
