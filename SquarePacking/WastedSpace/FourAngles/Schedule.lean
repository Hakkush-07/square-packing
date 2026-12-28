module

public import SquarePacking.WastedSpace.FourAngles.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The ordinary step and its rounding interval -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def side (left : Bool) : ℝ := if left then 1 else 0
def direction (left : Bool) : ℝ := 1 - 2 * side left
def factor (left : Bool) (u : ℝ) := 2 - direction left * u
def nextValue (left : Bool) (u p : ℝ) :=
  u + side left + direction left + factor left u * p

def target (f : Frame) (δ v : ℝ) := (f.m : ℝ) - 1 + f.p * v + 4 * δ

def window (f : Frame) (δ v : ℝ) := Icc (target f δ v) (target f δ v + 4 * f.t)

theorem side_cases (left : Bool) : side left = 0 ∨ side left = 1 := by
  cases left <;> simp [side]

theorem factor_bounds {left : Bool} {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1 / 4) :
    factor left u ∈ Icc 1 3 := by
  unfold factor direction
  rcases side_cases left with h | h <;> rw [h] <;> constructor <;> linarith

namespace Layer

variable {f : Frame} (l : Layer f)

def v := l.u + side l.left
def next := nextValue l.left l.u f.p
def μ := (1 - side l.left) * factor l.left l.u + side l.left
def outgoing := f.s - f.t * l.next
def level (δ : ℝ) := (l.b : ℝ) + 1 - side l.left + l.μ * f.p + 4 * δ
def rise (δ : ℝ) := l.level δ + l.outgoing

/-- The margin δ is left free. The estimates use only this interval,
which eventually contains the choice t^(3/4) + 2t. -/
structure Scheduled (W δ : ℝ) : Prop where
  exact_size : f.t * f.m = 1
  margin : δ ∈ Icc (100 * f.t) (1 / 100)
  width : W ∈ window f δ l.v
  round : l.b = ⌈(1 + target f δ l.next - W) / f.t⌉₊

theorem v_bounds : l.v ∈ Icc 0 2 := by
  unfold v
  rcases side_cases l.left with h | h <;> rw [h] <;> constructor <;> linarith [l.lo, l.hi]

theorem next_bounds : l.next ∈ Icc 0 2 := by
  have a := factor_bounds (left := l.left) l.lo l.hi
  have b := mul_le_mul_of_nonneg_right a.1 f.pnn
  have c := mul_le_mul_of_nonneg_right a.2 f.pnn
  unfold next nextValue direction
  rcases side_cases l.left with h | h <;> rw [h] <;> constructor <;>
    linarith [l.lo, l.hi, f.pnn, f.psmall]

theorem μ_bounds : l.μ ∈ Icc 1 3 := by
  have a := factor_bounds (left := l.left) l.lo l.hi
  unfold μ
  rcases side_cases l.left with h | h <;> rw [h] <;> constructor <;> linarith [a.1,a.2]

theorem σ_eq : l.σ = f.s - f.t * l.v := by
  unfold σ slope shear v side
  cases l.left <;> simp [Frame.σ]
  ring

theorem gap : l.σ - l.outgoing = f.t * (direction l.left + factor l.left l.u * f.p) := by
  rw [l.σ_eq, outgoing, next, nextValue, v]
  ring

theorem slopes {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 2) :
    f.s - f.t * v ∈ Icc 0 f.s ∧ f.s - f.t * v ∈ Icc (f.p - 2 * f.t) (f.p + f.t) := by
  have a := mul_le_mul_of_nonneg_left hv.2 f.ht.le
  have b := mul_nonneg f.ht.le hv.1
  have c := f.cs
  unfold Frame.c at c
  have d := mul_le_of_le_one_right f.ht.le (show f.s ≤ 1 by linarith [f.shi,f.psmall])
  constructor <;> constructor <;> linarith [f.slo, f.t_le, f.ht]

end Layer

/-- Bounds on the unrounded height in units of 1/t. -/
theorem unrounded {f : Frame} {W δ u : ℝ} {left : Bool} (lo : 0 ≤ u) (hi : u ≤ 1 / 4)
    (w : W ∈ window f δ (u + side left)) :
    1 + target f δ (nextValue left u f.p) - W ∈
      Icc (1 + direction left * f.p - 4 * f.t) (1 + direction left * f.p + 6 * f.t) := by
  have a := factor_bounds (left := left) lo hi
  have b := mul_nonneg (zero_le_one.trans a.1) (sq_nonneg f.p)
  have c := mul_le_mul_of_nonneg_right a.2 (sq_nonneg f.p)
  obtain ⟨wl,wh⟩ := w
  unfold target at wl wh
  unfold target nextValue
  constructor <;> linarith only [wl,wh,b,c,f.psq, sq_nonneg f.t]

theorem height_range {f : Frame} {W δ u : ℝ} {left : Bool} (lo : 0 ≤ u) (hi : u ≤ 1 / 4)
    (w : W ∈ window f δ (u + side left)) :
    3 / 4 ≤ 1 + target f δ (nextValue left u f.p) - W := by
  apply le_trans _ (unrounded lo hi w).1
  unfold direction
  rcases side_cases left with h | h <;> rw [h] <;> linarith [f.psmall, f.pnn, f.small]

/-- The ceiling produces a legal layer for every incoming width in the closed interval. -/
theorem schedule {f : Frame} (left : Bool) {W δ u : ℝ} (tm : f.t * f.m = 1)
    (margin : δ ∈ Icc (100 * f.t) (1 / 100)) (lo : 0 ≤ u) (hi : u ≤ 1 / 4)
    (w : W ∈ window f δ (u + side left)) :
    ∃ l : Layer f, l.left = left ∧ l.u = u ∧ l.Scheduled W δ := by
  let b := ⌈(1 + target f δ (nextValue left u f.p) - W) / f.t⌉₊
  have h : 3 / 4 ≤ b * f.t :=
    (height_range lo hi w).trans ((div_le_iff₀ f.ht).mp (Nat.le_ceil _))
  have tall : 3 * (f.m : ℝ) ≤ 4 * b := by
    apply le_of_mul_le_mul_right _ f.ht
    linarith
  exact ⟨⟨left,u,lo,hi,b,tall⟩, rfl, rfl, tm, margin, w, rfl⟩

end SquarePacking.WastedSpace.FourAngles
