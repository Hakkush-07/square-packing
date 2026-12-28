module

public import SquarePacking.WastedSpace.FourAngles.Schedule
import Mathlib.Tactic.Linarith

/-! # Width and height of a rounded step -/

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

theorem rounded :
    1 + target f δ l.next - W ≤ f.t * l.b ∧
    f.t * l.b < 1 + target f δ l.next - W + f.t := by
  have pos : 0 ≤ (1 + target f δ l.next - W) / f.t :=
    div_nonneg (le_trans (by norm_num) (height_range l.lo l.hi h.width)) f.ht.le
  have lo := (div_le_iff₀ f.ht).mp (Nat.le_ceil ((1 + target f δ l.next - W) / f.t))
  have hi := (lt_div_iff₀ f.ht).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one pos))
  rw [h.round]
  constructor <;> linarith only [lo,hi]

theorem height :
    f.t * l.b ∈ Icc (1 + direction l.left * f.p - 4 * f.t)
      (1 + direction l.left * f.p + 7 * f.t) := by
  obtain ⟨a,b⟩ := unrounded (left := l.left) l.lo l.hi h.width
  change _ ≤ 1 + target f δ l.next - W at a
  change 1 + target f δ l.next - W ≤ _ at b
  exact ⟨a.trans h.rounded.1, by linarith only [b,h.rounded.2]⟩

theorem close : f.t * l.b ∈ Icc (1 - 2 * f.p) (1 + 2 * f.p) := by
  obtain ⟨a,b⟩ := h.height
  unfold direction at a b
  rcases side_cases l.left with e | e <;> rw [e] at a b <;>
    constructor <;> linarith [f.t_le,f.ht]

theorem short : (l.b : ℝ) ≤ 3 / 2 * f.m := by
  apply le_of_mul_le_mul_left _ f.ht
  linarith only [h.exact_size, h.close.2, f.psmall]

theorem wide : W ∈ Icc ((f.m : ℝ) - 1) (f.m : ℝ) := by
  obtain ⟨a,b⟩ := h.width
  unfold target at a b
  constructor <;> linarith only [a,b,h.margin.1,h.margin.2,
    mul_nonneg f.pnn l.v_bounds.1, mul_le_mul_of_nonneg_left l.v_bounds.2 f.pnn,
    f.psmall, f.small, f.ht]

theorem shift : l.rise δ - l.b ∈ Icc 0 2 := by
  have a := mul_le_mul_of_nonneg_right l.μ_bounds.1 f.pnn
  have b := mul_le_mul_of_nonneg_right l.μ_bounds.2 f.pnn
  have s : l.outgoing ∈ Icc 0 f.s := (slopes l.next_bounds).1
  unfold rise level
  rcases side_cases l.left with e | e <;> rw [e] <;> constructor <;>
    linarith only [a,b,s.1,s.2,h.margin.1,h.margin.2,f.ht,f.psmall,f.pnn,f.shi]

theorem level_range : l.level δ ∈ Icc ((f.m : ℝ) / 2) (2 * f.m) := by
  have s : l.outgoing ∈ Icc 0 f.s := (slopes l.next_bounds).1
  obtain ⟨a,b⟩ := h.shift
  unfold rise at a b
  constructor <;> linarith only [a,b,s.1,s.2,f.shi,f.psmall,l.tall,h.short,f.mlarge]

theorem next_width : W - 1 + f.t * l.rise δ ∈ window f δ l.next := by
  have a := mul_nonneg f.ht.le h.shift.1
  have b := mul_le_mul_of_nonneg_left h.shift.2 f.ht.le
  constructor <;> linarith only [a,b,h.rounded.1,h.rounded.2,f.ht]

end Scheduled

end Layer

end SquarePacking.WastedSpace.FourAngles
