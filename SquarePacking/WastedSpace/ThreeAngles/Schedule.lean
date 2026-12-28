module

public import SquarePacking.WastedSpace.ThreeAngles.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A constant drift per pair and a closed rounding interval -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

def target (F : Layout) (v : ℝ) :=
  (F.pos.m : ℝ) - 1 + F.pos.p * (v - 1/2) + 400 * F.neg.t

def band (F : Layout) (T : ℝ) := Icc T (T + 4 * F.neg.t)
def window (F : Layout) (v : ℝ) := band F (target F v)

variable {F : Layout} {W : ℝ}

theorem window_bounds {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 2) (w : W ∈ window F v) :
    W ∈ Icc ((F.pos.m : ℝ) - 2) (F.pos.m : ℝ) := by
  obtain ⟨a,b⟩ := w
  unfold target at a b
  constructor <;> linarith only [a,b,mul_nonneg F.pos.pnn hv.1,
    mul_le_mul_of_nonneg_left hv.2 F.pos.pnn,F.pos.psmall,F.small,F.neg.ht]

namespace Layer

def input (left : Bool) (u : ℝ) := if left then u + 2/3 else u
def change (left : Bool) (p : ℝ) := if left then -2/3 + 4/9*p else 2/3 + 2*p

theorem change_bounds (F : Layout) (left : Bool) : |change left F.pos.p| ≤ 1 := by
  unfold change
  rw [abs_le]
  split <;> constructor <;> linarith [F.pos.pnn,F.pos.psmall]

variable (l : Layer F)

def next := l.v + change l.left F.pos.p
def outgoing := F.pos.s - F.pos.t * l.next
def level := (l.b : ℝ) + (if l.left then F.pos.p else 2/3 + 2*F.pos.p) + 400*F.neg.t
def rise := l.level + l.outgoing

theorem next_bounds : l.next ∈ Icc (0 : ℝ) 2 := by
  unfold next change v
  cases e : l.left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [l.lo,l.hi,F.pos.pnn,F.pos.psmall]

theorem gap : l.σ - l.outgoing = F.pos.t * change l.left F.pos.p := by
  unfold σ shear outgoing next
  ring

theorem slopes : l.outgoing ∈ Icc 0 F.pos.s ∧
    l.outgoing ∈ Icc (F.pos.p - 2 * F.neg.t) (F.pos.p + F.neg.t) :=
  F.slopes l.next_bounds

theorem slope_bounds : l.σ ∈ Icc (F.pos.p - 2 * F.neg.t) (F.pos.p + F.neg.t) :=
  (F.slopes ⟨l.v_bounds.1,by linarith [l.v_bounds.2]⟩).2

structure Scheduled (W : ℝ) : Prop where
  width : W ∈ window F l.v
  round : l.b = ⌈(1 + target F l.next - W) / F.neg.t⌉₊

theorem unrounded {u : ℝ} {left : Bool} (w : W ∈ window F (input left u)) :
    1 + target F (input left u + change left F.pos.p) - W ∈
      Icc (1 - 2 * F.pos.p) (1 + F.pos.p) := by
  obtain ⟨a,b⟩ := w
  obtain ⟨c,d⟩ := abs_le.mp (change_bounds F left)
  unfold target at a b ⊢
  constructor <;> linarith only [a,b,F.tp,F.neg.ht,
    mul_le_mul_of_nonneg_left c F.pos.pnn,mul_le_mul_of_nonneg_left d F.pos.pnn]

theorem schedule (left : Bool) {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1 / 4)
    (w : W ∈ window F (input left u)) :
    ∃ l : Layer F, l.left = left ∧ l.u = u ∧ l.Scheduled W := by
  let n := ⌈(1 + target F (input left u + change left F.pos.p) - W) / F.neg.t⌉₊
  have a : 1 - 2 * F.pos.p ≤ n * F.neg.t :=
    (unrounded w).1.trans ((div_le_iff₀ F.neg.ht).mp (Nat.le_ceil _))
  have b : 0 < (n : ℝ) :=
    pos_of_mul_pos_left (by linarith [F.pos.psmall] : 0 < n * F.neg.t) F.neg.ht.le
  exact ⟨⟨left,u,lo,hi,n,b⟩,rfl,rfl,w,rfl⟩

namespace Scheduled

variable {l} (h : l.Scheduled W)
include h

theorem wide : W ∈ Icc ((F.pos.m : ℝ) - 2) (F.pos.m : ℝ) :=
  window_bounds ⟨l.v_bounds.1,by linarith [l.v_bounds.2]⟩ h.width

theorem rounded :
    1 + target F l.next - W ≤ F.neg.t * l.b ∧
    F.neg.t * l.b < 1 + target F l.next - W + F.neg.t := by
  have pos : 0 ≤ (1 + target F l.next - W) / F.neg.t :=
    div_nonneg (by
      have e : 1 - 2 * F.pos.p ≤ 1 + target F l.next - W :=
        (unrounded (left := l.left) (u := l.u) h.width).1
      linarith [F.pos.psmall]) F.neg.ht.le
  have lo := (div_le_iff₀ F.neg.ht).mp (Nat.le_ceil ((1 + target F l.next - W) / F.neg.t))
  have hi := (lt_div_iff₀ F.neg.ht).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one pos))
  rw [h.round]
  constructor <;> linarith only [lo,hi]

theorem close : F.neg.t * l.b ∈ Icc (1 - 2 * F.pos.p) (1 + 2 * F.pos.p) := by
  have e : 1 + target F l.next - W ∈ Icc (1 - 2 * F.pos.p) (1 + F.pos.p) :=
    unrounded (left := l.left) (u := l.u) h.width
  exact ⟨e.1.trans h.rounded.1, by linarith only [e.2,h.rounded.2,F.tp,F.neg.ht]⟩

theorem size : (l.b : ℝ) ∈ Icc (3 / 5 * (F.pos.m : ℝ)) (4 / 5 * F.pos.m) := by
  constructor <;> apply le_of_mul_le_mul_left _ F.neg.ht <;>
    linarith only [F.tm,h.close.1,h.close.2,F.pos.psmall]

omit h in
theorem shift (l : Layer F) : l.rise - l.b ∈ Icc (0 : ℝ) 2 := by
  unfold rise level
  split <;> constructor <;> linarith only [l.slopes.1.1,l.slopes.2.2,F.neg.ht,
    F.pos.psmall,F.pos.pp,F.small]

theorem rise_bounds : l.rise ∈ Icc ((F.pos.m : ℝ) / 2) (F.pos.m : ℝ) := by
  constructor <;> linarith only [(shift l).1,(shift l).2,h.size.1,h.size.2,F.pos.mlarge]

theorem level_range : l.level ∈ Icc ((F.pos.m : ℝ) / 2) (2 * F.pos.m) := by
  unfold level
  split <;> constructor <;> linarith only [h.size.1,h.size.2,F.pos.mlarge,F.pos.psmall,
    F.small,F.neg.ht,F.pos.pp]

theorem next_width : W - 1 + F.neg.t * l.rise ∈ window F l.next := by
  constructor <;> linarith only [mul_nonneg F.neg.ht.le (shift l).1,
    mul_le_mul_of_nonneg_left (shift l).2 F.neg.ht.le,h.rounded.1,h.rounded.2,F.neg.ht]

end Scheduled
end Layer

end SquarePacking.WastedSpace.ThreeAngles
