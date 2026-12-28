module

public import SquarePacking.WastedSpace.FourAngles.Trial
public import SquarePacking.WastedSpace.NonintegerOptima.Sides
import SquarePacking.Finite.Goebel.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A side bound uniform in the prescribed count -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Real NonintegerOptima

/-- Distance to the first grid at or above the area bound. -/
def gridGap (n : ℕ) := (⌈√n⌉₊ : ℝ) - √n

theorem gap_bounds (n : ℕ) : gridGap n ∈ Ico (0 : ℝ) 1 := by
  unfold gridGap
  exact ⟨sub_nonneg.mpr (Nat.le_ceil _), by linarith [Nat.ceil_lt_add_one (sqrt_nonneg (n : ℝ))]⟩

/-- The second error is smaller but independent of the distance to the grid. -/
theorem inverse {n : ℕ} (large : 2 ^ 370 ≤ n) :
    CompressionAngles.side 4 n ≤ √n +
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) +
      14500 * gridGap n ^ (9 / 20 : ℝ) / (n : ℝ) ^ (9 / 40 : ℝ) +
      65 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have nn := Nat.cast_nonneg (α := ℝ) n
  have big : 32 * 512 ^ 20 ≤ √n := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (sqrt_nonneg _)
    rw [sq_sqrt nn]
    have h : (2 : ℝ) ^ 370 ≤ n := by exact_mod_cast large
    refine le_trans ?_ h
    rw [show 370 = 37 * 10 by decide,pow_mul]
    norm_num
  have rp := (gap_bounds n).1
  have pos : 0 ≤ √n + excess (√n) (gridGap n) := by
    unfold excess sideCoefficient
    positivity
  have fit := side_le (n := n) (b := 4)
    ⟨pos, packing_of_le_orientationPackingNumber (trial_count big (sq_sqrt nn))⟩
  have pow (u : ℝ) : (√n) ^ u = (n : ℝ) ^ (1/2 * u) := by
    rw [sqrt_eq_rpow, rpow_mul nn]
  unfold excess at fit
  rw [pow,pow,pow,show (1/2 : ℝ) * (2/5) = 1/5 by norm_num,
    show (1/2 : ℝ) * (9/20) = 9/40 by norm_num,
    show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at fit
  simpa only [add_assoc] using fit

private theorem small_count {n : ℕ} (hn : 0 < n) (small : n ≤ 2 ^ 370) :
    CompressionAngles.side 4 n ≤ √n + 610000 / (n : ℝ) ^ (9 / 40 : ℝ) := by
  obtain ⟨h,P,a⟩ := side_attained (by decide : 1 ≤ 3) n
  have more : CompressionAngles.side 4 n ≤ CompressionAngles.side 3 n :=
    side_le ⟨h,P,a.mono (by decide)⟩
  refine (more.trans (Goebel.side_three hn)).trans (add_le_add_right ?_ _)
  have np : 0 < (n : ℝ) := by positivity
  have root : (n : ℝ) ^ (1 / 40 : ℝ) ≤ 610 := by
    apply le_of_pow_le_pow_left₀ (by decide : (40 : ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast np.le, show (1 / 40 : ℝ) * (40 : ℕ) = 1 by norm_num, rpow_one]
    have hi : (n : ℝ) ≤ 2 ^ 370 := by exact_mod_cast small
    apply hi.trans
    rw [show 370 = 37 * 10 by decide,pow_mul]
    norm_num
  rw [show (9 / 40 : ℝ) = 1/40 + 1/5 by norm_num,rpow_add np,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right root
    (show 0 ≤ (n : ℝ) ^ (1 / 5 : ℝ) by positivity)]

theorem all_counts {n : ℕ} (hn : 0 < n) :
    CompressionAngles.side 4 n ≤ √n +
      sideCoefficient * gridGap n ^ (2 / 5 : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) +
      610000 / (n : ℝ) ^ (9 / 40 : ℝ) := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have rp := (gap_bounds n).1
  rcases le_total n (2 ^ 370) with small | large
  · have c : 0 ≤ sideCoefficient * gridGap n ^ (2 / 5 : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) := by
      unfold sideCoefficient
      positivity
    linarith only [small_count hn small,c]
  have gap := rpow_le_rpow rp (gap_bounds n).2.le (by norm_num : (0 : ℝ) ≤ 9/20)
  rw [one_rpow] at gap
  have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gap
    (by norm_num : (0 : ℝ) ≤ 14500)) (by positivity : 0 ≤ (n : ℝ) ^ (9 / 40 : ℝ))
  have b := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 65)
    (by positivity) (rpow_le_rpow_of_exponent_le h (by norm_num : (9 / 40 : ℝ) ≤ 1 / 4))
  have c := add_le_add a b
  rw [← add_div] at c
  have d := c.trans (div_le_div_of_nonneg_right (by norm_num : (14500 : ℝ)*1 + 65 ≤ 610000)
    (by positivity))
  linarith only [inverse large,d]

end SquarePacking.WastedSpace.FourAngles

namespace SquarePacking.WastedSpace

open Real

/-- Uniform in the prescribed count. The leading correction vanishes at a perfect
square. For large n, `FourAngles.inverse` gives the smaller, weighted error. -/
theorem four_orientation_side {n : ℕ} (hn : 0 < n) :
    let ρ := (⌈√n⌉₊ : ℝ) - √n
    minimumSide n ≤ CompressionAngles.side 4 n ∧
      CompressionAngles.side 4 n ≤ √n +
        10 / 3 * (3 : ℝ) ^ (2 / 5 : ℝ) * ρ ^ (2 / 5 : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ) +
        610000 / (n : ℝ) ^ (9 / 40 : ℝ) :=
  ⟨NonintegerOptima.minimum_le (by decide) n, FourAngles.all_counts hn⟩

end SquarePacking.WastedSpace
