module

public import SquarePacking.WastedSpace.FourAngles.RowBounds
public import SquarePacking.WastedSpace.FourAngles.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Horizontal clearance up to the last tile in a row -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

theorem offset_eq (i : ℕ) : (l.offset i : ℝ) = side l.left * l.omitted i := by
  unfold offset side
  cases l.left <;> simp

namespace Scheduled

variable {l} {W δ : ℝ} (h : l.Scheduled W δ)
include h

theorem scale {n : ℕ} (hn : n ≤ f.m) : f.t * n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg f.ht.le (Nat.cast_nonneg _), ?_⟩
  rw [← h.exact_size]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) f.ht.le

theorem reserve_upper {i : ℕ} (hn : l.omitted i < f.m) :
    l.reserve i ≤ (1 - side l.left) * l.omitted i + f.t := by
  have e := mul_le_mul_of_nonneg_left (h.scale hn.le).2 f.ht.le
  have g := mul_le_mul_of_nonneg_left f.Dhi (Nat.cast_nonneg (α := ℝ) (l.omitted i))
  unfold reserve side
  cases l.left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    linarith only [g,e,f.ht]

theorem row_span {i : ℕ} (hn : l.omitted i < f.m) :
    l.lastStart i + l.C + l.reserve i ≤ (f.m : ℝ) + f.p -
      (1 - f.t * l.omitted i) + l.v * f.p * (1 - f.t * l.omitted i) + 2 * f.t := by
  have c : (l.omitted i : ℝ) < f.m := by exact_mod_cast hn
  have b := mul_le_mul_of_nonneg_left l.step_upper (sub_nonneg.mpr c.le)
  have tm := h.exact_size
  unfold lastStart
  rw [l.offset_eq]
  linarith only [b, l.step_lo, h.reserve_upper hn, l.sin_bounds.1, tm,
    congrArg (fun z => l.v * f.p * z) tm, congrArg (fun z => f.t * z) tm,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (l.omitted i)) (sq_nonneg f.t)]

theorem row_start {i : ℕ} (hn : l.omitted i < f.m) :
    1 - (1 - side l.left) * (f.t * l.omitted i) - 2 * f.t ≤ f.t * l.lastStart i := by
  have a : (l.omitted i : ℝ) + 1 ≤ f.m := by exact_mod_cast hn
  have b := mul_le_mul_of_nonneg_left (l.clo.trans l.step_lo)
    (show 0 ≤ (f.m : ℝ) - l.omitted i - 1 by linarith)
  unfold Frame.c at b
  have c : (f.m : ℝ) - (1 - side l.left) * l.omitted i - 2 ≤ l.lastStart i := by
    unfold lastStart
    rw [l.offset_eq]
    linarith only [l.pp,b,h.exact_size,(h.scale hn.le).1,f.ht]
  linarith only [mul_le_mul_of_nonneg_left c f.ht.le,h.exact_size]

theorem row_shear {i : ℕ} (hn : l.omitted i < f.m) :
    f.p * (1 - (1 - side l.left) * (f.t * l.omitted i)) - 4 * f.t ≤
      f.t * l.σ * l.lastStart i := by
  have b : 1 - (1 - side l.left) * (f.t * l.omitted i) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨a,c⟩ := h.scale hn.le
    rcases side_cases l.left with e | e <;> rw [e] <;> constructor <;> linarith
  have low : f.p - 2 * f.t ≤ l.σ := by
    rw [l.σ_eq]
    exact (slopes l.v_bounds).2.1
  have high : l.σ ≤ 1 := by linarith [l.σle,f.shi,f.psmall]
  linarith only [mul_le_mul_of_nonneg_left (h.row_start hn) l.σp.le,
    mul_le_mul_of_nonneg_right low b.1, mul_le_mul_of_nonneg_left b.2 f.ht.le,
    mul_le_mul_of_nonneg_left high f.ht.le]

theorem clearance : l.RowClearance W := by
  intro i hi hn
  have bal := (h.balance hi.le (l.aligned_row i)).1
  have side_eq : l.v - (1 - side l.left) = -(direction l.left - l.u) := by
    unfold v direction
    ring
  have width := h.width.1
  unfold target at width
  unfold ratio at bal
  unfold rightEdge
  linarith only [h.row_span hn, h.row_shear hn, bal, width, h.margin.1, f.ht,
    congrArg (fun z => z * f.p * (f.t * l.omitted i)) side_eq,
    mul_nonneg f.ht.le l.pp.le,
    mul_le_mul_of_nonneg_left l.pitch_lower
      (mul_nonneg f.ht.le (Nat.cast_nonneg (α := ℝ) i))]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
