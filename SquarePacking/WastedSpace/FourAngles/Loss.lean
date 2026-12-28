module

public import SquarePacking.WastedSpace.FourAngles.Rounding
public import SquarePacking.WastedSpace.FourAngles.Metrics
public import SquarePacking.WastedSpace.FourAngles.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Loss for one ordinary layer, including the rounded strip -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

namespace Scheduled

variable {l} {W δ : ℝ} (h : l.Scheduled W δ)
include h

theorem rise_bounds : l.rise δ ∈ Icc (3 / 4 * (f.m : ℝ)) (2 * f.m) := by
  constructor <;> linarith only [h.shift.1,h.shift.2,l.tall,h.short,f.mlarge]

theorem deviation : |l.rise δ - f.m| ≤ 3 * (f.m : ℝ) * f.p := by
  have a := mul_le_mul_of_nonneg_left h.close.1 (Nat.cast_nonneg (α := ℝ) f.m)
  have b := mul_le_mul_of_nonneg_left h.close.2 (Nat.cast_nonneg (α := ℝ) f.m)
  have eq := congrArg (fun z => z * (l.b : ℝ)) h.exact_size
  rw [abs_le]
  constructor <;> linarith only [a,b,eq,h.shift.1,h.shift.2,f.mp]

theorem linear : f.p * l.v * (l.rise δ - f.m) ≤ 12 := by
  have a := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.deviation)
    (mul_nonneg f.pnn l.v_bounds.1)
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l.v_bounds.2 f.pnn)
    (show 0 ≤ 3 * (f.m : ℝ) * f.p by linarith only [f.mp])
  linarith only [a,b, mul_le_mul_of_nonneg_left (p_sq f) (Nat.cast_nonneg (α := ℝ) f.m),
    h.exact_size]

theorem quadratic : f.t / 2 * (l.rise δ - f.m) ^ 2 ≤ 9 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) h.deviation 2
  rw [sq_abs] at a
  have b := mul_le_mul_of_nonneg_left a f.ht.le
  have c := congrArg (fun z => z * (f.m : ℝ) * f.p ^ 2) h.exact_size
  linarith only [b,c, mul_le_mul_of_nonneg_left (p_sq f) (Nat.cast_nonneg (α := ℝ) f.m),
    h.exact_size]

theorem error : 100 ≤ (f.m : ℝ) * δ := by
  linarith only [mul_le_mul_of_nonneg_left h.margin.1 (Nat.cast_nonneg (α := ℝ) f.m),
    h.exact_size]

/-- Compare the two count targets. The bound is independent of H, even
though the number of upright tiles in the additional strip grows with H. -/
theorem loss (H : ℝ) :
    budget f.m f.t f.s W H l.v -
      budget f.m f.t f.s (W - 1 + f.t * l.rise δ) (H - l.rise δ) l.next -
      (f.m * (l.b : ℝ) + (H - l.rise δ - 1)) ≤
      f.m * f.p * (2 + l.u / 2) + 16 * f.m * δ := by
  let w := W - target f δ l.v
  have w₀ : w ∈ Icc 0 (4 * f.t) :=
    ⟨sub_nonneg.mpr h.width.1, by unfold w; linarith only [h.width.2]⟩
  have width : W = (f.m : ℝ) - 1 + f.p * l.v + 4 * δ + w := by
    unfold w target
    ring
  have count := ordinary_step f.m f.t f.s W H l.v l.next l.b (l.rise δ) l.u
    (side l.left) f.p (factor l.left l.u) l.μ δ w l.outgoing h.exact_size
    (side_cases _) rfl rfl rfl rfl width rfl
  have a := mul_le_mul (show 4 * δ + w ≤ 5 * δ by linarith [w₀.2,h.margin.1,f.ht])
    h.rise_bounds.2 (by linarith [h.rise_bounds.1, f.mlarge]) (by linarith [h.margin.1, f.ht])
  have up : l.outgoing ≤ f.p + f.t := (slopes l.next_bounds).2.2
  have b := mul_le_mul_of_nonneg_left
    (show 4 * δ + l.outgoing - f.p ≤ 5 * δ by linarith [h.margin.1,f.ht])
    (Nat.cast_nonneg (α := ℝ) f.m)
  linarith only [a,b,count,h.linear,h.quadratic,h.error]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
