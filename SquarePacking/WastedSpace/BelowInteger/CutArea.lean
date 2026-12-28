module

public import SquarePacking.WastedSpace.BelowInteger.BlockLoss
public import SquarePacking.WastedSpace.BelowInteger.Bends
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the two outer margins of an end trapezoid

The cut primitive is the integral up to the roof intersection, less
the triangle beyond the roof. Each bend below that height contributes
its signed triangle. The two tips we discard have explicit areas.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.BelowInteger.Block

variable {X : ℝ → ℝ} {C V H Y χ z s g : ℝ}

theorem linear_area (s g Y : ℝ) :
    (∫ y in (0 : ℝ)..Y, s + g * y) = s * Y + g * Y ^ 2 / 2 := by
  have int : IntervalIntegrable (fun y => g * y) volume 0 Y :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [intervalIntegral.integral_add intervalIntegrable_const int,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  ring

private theorem triangle {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ Y) :
    (∫ y in (0 : ℝ)..Y, max (t - y) 0) = t ^ 2 / 2 := by
  have c : Continuous (fun y => max (t - y) 0) := by fun_prop
  have l : (∫ y in (0 : ℝ)..t, max (t - y) 0) = ∫ y in (0 : ℝ)..t, t + (-1) * y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le lo]
    intro y hy
    dsimp
    rw [max_eq_left (sub_nonneg.mpr hy.2)]
    ring
  have u : (∫ y in t..Y, max (t - y) 0) = ∫ _ in t..Y, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hi]
    exact fun _ hy => max_eq_right (sub_nonpos.mpr hy.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 t)
    (c.intervalIntegrable t Y),l,u,linear_area,intervalIntegral.integral_zero]
  ring

theorem Profile.continuous (h : Profile X s g H C V) : Continuous X := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := h
  rw [show X = _ from funext eq]
  fun_prop

theorem Profile.integral_eq (h : Profile X s g H C V) (le : H ≤ Y) :
    (∫ y in (0 : ℝ)..Y, X y) = s * Y + g * Y ^ 2 / 2 + C := by
  obtain ⟨n,b,t,bounds,eq,_,cut⟩ := h
  have int (i : Fin n) : IntervalIntegrable (fun y => b i * max (t i - y) 0) volume 0 Y :=
    (show Continuous (fun y : ℝ => b i * max (t i - y) 0) by fun_prop).intervalIntegrable ..
  have tail : IntervalIntegrable (fun y => ∑ i, b i * max (t i - y) 0) volume 0 Y :=
    (show Continuous (fun y : ℝ => ∑ i, b i * max (t i - y) 0) by fun_prop).intervalIntegrable ..
  have line : IntervalIntegrable (fun y => s + g * y) volume 0 Y :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable ..
  rw [show X = _ from funext cut,intervalIntegral.integral_add line tail,linear_area,
    intervalIntegral.integral_finsetSum (fun i _ => int i),← eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,triangle (bounds i).1 ((bounds i).2.trans le)]
  ring

theorem crossing (hd : 0 < d z g) (χ s : ℝ) :
    height χ z s g = χ + z * (s + g * height χ z s g) := by
  have e := div_mul_cancel₀ (χ + z * s) hd.ne'
  change height χ z s g * (1 - z * g) = χ + z * s at e
  linarith only [e]

theorem left_area (hz : 0 < z) (hd : 0 < d z g) (χ s : ℝ) :
    (∫ y in (0 : ℝ)..χ, s + g * y) =
      value χ z s g - z * (s + g * χ) ^ 2 / (2 * d z g) := by
  rw [linear_area]
  unfold value primitive
  field_simp
  unfold d
  ring

def area (χ z S : ℝ) := S * χ + z * S ^ 2 / 2

private theorem primitive_area (hz : 0 < z) (hd : 0 < d z g) (χ s : ℝ) :
    let y := height χ z s g
    value χ z s g = s * y + g * y ^ 2 / 2 - (y - χ) ^ 2 / (2 * z) := by
  dsimp only
  unfold height value primitive
  field_simp
  unfold d
  ring

theorem Profile.right_area (h : Profile X s g H C V)
    (hz : 0 < z) (hd : 0 < d z g) (le : H ≤ height χ z s g) (S : ℝ) :
    let Y := height χ z s g
    (∫ y in (0 : ℝ)..Y, S - X (Y - y)) =
      area χ z S - (value χ z s g + C) - z * (S - (s + g * Y)) ^ 2 / 2 := by
  intro Y
  have int : IntervalIntegrable (fun y => X (Y - y)) volume 0 Y :=
    (h.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable ..
  rw [intervalIntegral.integral_sub intervalIntegrable_const int,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,h.integral_eq le,
    intervalIntegral.integral_const,smul_eq_mul,primitive_area hz hd]
  have eq : Y - χ = z * (s + g * Y) := by linarith only [crossing hd χ s]
  have fee : (Y - χ) ^ 2 / (2 * z) = z * (s + g * Y) ^ 2 / 2 := by
    rw [eq]
    field_simp
  unfold area
  linarith only [fee,congrArg (fun r => S * r) eq]

end SquarePacking.WastedSpace.BelowInteger.Block
