module

public import SquarePacking.SquareCovering.Sharp.Fractions
public import SquarePacking.WastedSpace.Row
import SquarePacking.WastedSpace.BelowInteger.Relative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # When covering excess and packing waste agree to first order -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

open WastedSpace FourAngles

/-- The covering coefficient is twice the shift coefficient for the first
extra square in a packing. -/
theorem Sharp.coefficient_eq_twice : Sharp.coefficient = 2 * sideCoefficient := by
  unfold Sharp.coefficient sideCoefficient
  rw [show (2 / 5 : ℝ) = 1 - 3 / 5 by norm_num, Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
    Real.rpow_one]
  ring

/-- The two unrestricted problems have the same coefficient throughout
the open row. The fractional part may vary with the integer part. -/
theorem fraction_comparison {r : ℕ → ℝ} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (lim : Tendsto r atTop (𝓝 c)) :
    (fun k => excess ⊤ (k + r k)) ~[atTop] (fun k => minimumWaste (k + r k)) ∧
    (fun k => minimumWaste (k + r k)) ~[atTop]
      (fun k : ℕ => Sharp.coefficient * (1 - c) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have hr := lim.eventually (Ioo_mem_nhds hc.1 hc.2)
  have cover := moving_fraction_excess_limit (hr.mono fun _ h => Ioo_subset_Ioc_self h) lim
  have pack := (moving_fraction_waste_limits hc.1
    (hr.mono fun _ h => Ioo_subset_Icc_self h) lim).1
  rw [Row.coefficient_eq hc.2.le, ← Sharp.coefficient_eq_twice] at pack
  have pos := mul_pos Sharp.coefficient_pos
    (Real.rpow_pos_of_pos (sub_pos.mpr hc.2) (2 / 5 : ℝ))
  have w := Sharp.equivalent_of_limit pos pack
  exact ⟨(Sharp.equivalent_of_limit pos cover).trans w.symm, w⟩

/-- In particular the common half-integer coefficient is 10 (2/3)^(3/5). -/
theorem half_integer_asymptotics :
    (fun k : ℕ => excess ⊤ (k + 1 / 2)) ~[atTop]
      (fun k : ℕ => minimumWaste (k + 1 / 2)) ∧
    (fun k : ℕ => minimumWaste (k + 1 / 2)) ~[atTop]
      (fun k : ℕ => 10 * (2 / 3 : ℝ) ^ (3 / 5 : ℝ) * (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have h := fraction_comparison (c := 1 / 2) (by norm_num)
    (tendsto_const_nhds (α := ℕ) (f := atTop))
  have half : Sharp.coefficient * (1 - 1 / 2) ^ (2 / 5 : ℝ) =
      10 * (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by
    rw [Sharp.coefficient, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
      Real.div_rpow (by norm_num) (by norm_num)]
    have htwo : (2 : ℝ) ^ (3 / 5 : ℝ) * 2 ^ (2 / 5 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    field_simp
    linarith only [htwo]
  rwa [half] at h

-- Replacing one of two nonnegative costs by an equivalent cost preserves
-- their minimum, even if the other cost is much smaller.
private theorem min_equivalent {g u v : ℕ → ℝ} (hg : ∀ᶠ k in atTop, 0 ≤ g k)
    (hv : ∀ᶠ k in atTop, 0 ≤ v k) (h : u ~[atTop] v) :
    (fun k => min (g k) (u k)) ~[atTop] (fun k => min (g k) (v k)) := by
  apply IsLittleO.of_bound
  intro ε pe
  let δ := min ε 1
  have pd : 0 < δ := by unfold δ; positivity
  filter_upwards [hg, hv, h.isLittleO.def pd] with k pg pv close
  rw [Pi.sub_apply, Real.norm_of_nonneg pv, Real.norm_eq_abs, abs_le] at close
  have lo : (1 - δ) * min (g k) (v k) ≤ min (g k) (u k) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (min_le_right ε 1))]
    exact min_le_min (mul_le_of_le_one_left pg (sub_le_self _ pd.le)) (by linarith only [close.1])
  have hi : min (g k) (u k) ≤ (1 + δ) * min (g k) (v k) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min (le_mul_of_one_le_left pg (le_add_of_nonneg_right pd.le))
      (by linarith only [close.2])
  apply le_trans _ (mul_le_mul_of_nonneg_right (min_le_left ε 1) (norm_nonneg _))
  change ‖min (g k) (u k) - min (g k) (v k)‖ ≤ δ * ‖min (g k) (v k)‖
  rw [Real.norm_of_nonneg (le_min pg pv), Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [lo, hi]

/-- The grid is the only competing term in the relative packing law.
The fractional part may approach either endpoint within the stated range. -/
theorem relative_comparison {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Ioo (0 : ℝ) 1)
    (apart : Tendsto (fun k => (1 - r k) * (k : ℝ) ^ (3 / 7 : ℝ)) atTop atTop) :
    (fun k => minimumWaste (k + r k)) ~[atTop]
      (fun k => min (2 * k * r k + r k ^ 2) (excess ⊤ (k + r k))) := by
  have cover : (fun k => excess ⊤ (k + r k)) ~[atTop]
      (fun k => coefficientAt (r k) * (k : ℝ) ^ (3 / 5 : ℝ)) := by
    apply isEquivalent_of_tendsto_one
    have h := (fraction_excess_relative hr apart).div_const Sharp.coefficient
    rw [div_self Sharp.coefficient_pos.ne'] at h
    apply h.congr'
    filter_upwards [hr] with k hk
    rw [Pi.div_apply, Row.coefficient_eq hk.2.le, ← Sharp.coefficient_eq_twice,
      mul_assoc, ← div_mul_eq_div_div_swap]
  have pack := BelowInteger.relative_waste (hr.mono fun _ h => Ioo_subset_Ico_self h) apart
  refine pack.trans (min_equivalent ?_ ?_ cover).symm
  · filter_upwards [hr] with k hk
    have := hk.1
    positivity
  · filter_upwards [hr] with k hk
    rw [Row.coefficient_eq hk.2.le, ← Sharp.coefficient_eq_twice]
    have := sub_pos.mpr hk.2
    have := Sharp.coefficient_pos
    positivity

/-- At the inverse-square shift the grid attains the area bound, since
the extra area is strictly less than one from k = 3 onwards. -/
theorem inverse_square_waste {k : ℕ} (hk : 3 ≤ k) :
    minimumWaste (k + 1 / (k : ℝ) ^ 2) = 2 / (k : ℝ) + 1 / (k : ℝ) ^ 4 := by
  have big : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have pk : 0 < (k : ℝ) := by linarith
  let L := (k : ℝ) + 1 / (k : ℝ) ^ 2
  have pl : 0 ≤ L := by unfold L; positivity
  have area : L * L = (k : ℝ) ^ 2 + (2 / (k : ℝ) + 1 / (k : ℝ) ^ 4) := by
    unfold L
    field_simp
    ring
  have small : L * L < (k : ℝ) ^ 2 + 1 := by
    rw [area]
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) big
    have t := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 ^ 4)
      (pow_le_pow_left₀ (by norm_num) big 4)
    linarith only [h, t]
  have count : packingNumber L L = k ^ 2 := by
    apply le_antisymm
    · have gap : (packingNumber L L : ℝ) < (k : ℝ) ^ 2 + 1 :=
        (sub_nonneg.mp (Row.waste_nonneg pl)).trans_lt small
      exact Nat.le_of_lt_succ (by exact_mod_cast gap)
    · have le : (k : ℝ) ≤ L := le_add_of_nonneg_right (by positivity)
      simpa only [Fintype.card_prod, Fintype.card_fin, sq] using
        ((integerGrid k k).enlarge le le).card_le_packingNumber pl pl
  change L * L - (packingNumber L L : ℝ) = _
  rw [count, Nat.cast_pow, area, add_sub_cancel_left]

/-- A sequence on which packing waste vanishes but covering excess
retains the full leading coefficient. -/
theorem inverse_square_contrast :
    Tendsto (fun k : ℕ => minimumWaste (k + 1 / (k : ℝ) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => excess ⊤ (k + 1 / (k : ℝ) ^ 2) / (k : ℝ) ^ (3 / 5 : ℝ))
      atTop (𝓝 Sharp.coefficient) := by
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  have shift := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp grow)
  constructor
  · have h := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop grow).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp grow))
    rw [zero_add] at h
    exact h.congr' ((eventually_ge_atTop 3).mono fun _ hk => (inverse_square_waste hk).symm)
  · have h := moving_fraction_excess_limit (c := 0) (r := fun k => 1 / (k : ℝ) ^ 2)
      (by
        filter_upwards [grow.eventually (eventually_gt_atTop 0),
          shift.eventually_le_const zero_lt_one] with k hk le
        exact ⟨by positivity, le⟩) shift
    simpa using h

end SquarePacking.SquareCovering
