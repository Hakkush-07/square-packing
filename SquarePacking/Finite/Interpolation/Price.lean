module

public import SquarePacking.Deficiency.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The cost of a tapered contraction

The price is the old mass, less the mass removed from the core and four walls,
plus a bound for the cost of turning the tiles. Each band of a wall profile
can be retained or discarded independently. A jump count can be negative
when the band joins the wall to the core.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.Interpolation

/-- Change in variation and wall integral, both already weighted by layer height. -/
structure Band where
  jumps : ℝ
  area : ℝ

/-- The free length between the two constant end pieces is W + r.
The geometric argument uses W + r = w - 1.416. -/
structure Board where
  L : ℝ
  w : ℝ
  u : ℝ
  q : ℝ
  r : ℝ
  W : ℝ
  ramp : 0 < r
  width : r ≤ W
  span : W + r = w - 1.416
  core : w ≤ L
  count : ℕ
  band : Fin count → Band
  variation : ∀ I : Finset (Fin count), 0 ≤ 1 + ∑ i ∈ I, (band i).jumps
  remainder : ∀ I : Finset (Fin count), 0 ≤ q - ∑ i ∈ I, (band i).area

namespace Board

variable (b : Board)

theorem W_pos : 0 < b.W := b.ramp.trans_le b.width
theorem W_lt : b.W < b.L := by linarith [b.span, b.ramp, b.core]

def beta := 0.0325 / b.r
def side (t : ℝ) := (b.L - t * b.W) / (1 + b.beta * t / (1 - t))

/-- Coefficients per unit of contraction. Writing the first term as a sum
makes monotonicity transparent even at the switch in the chord estimate. -/
def jumpRate (t : ℝ) :=
  0.26 * (b.W / (1 - t) +
    (t * (b.r / 3) + min 1.415 (1 + 1 / (2 * b.r * (1 - t)))) / (1 - t) ^ 2)

def lineRate (t : ℝ) :=
  2 * (b.W + min 1.415 (0.5 + 1 / (2 * b.r))) / (1 - t)

def variationAt (I : Finset (Fin b.count)) := 1 + ∑ i ∈ I, (b.band i).jumps
def remaining (I : Finset (Fin b.count)) := b.q - ∑ i ∈ I, (b.band i).area

def cost (t : ℝ) (I : Finset (Fin b.count)) :=
  b.jumpRate t * b.variationAt I + b.lineRate t * b.remaining I

def change (t : ℝ) (i : Fin b.count) :=
  b.jumpRate t * (b.band i).jumps - b.lineRate t * (b.band i).area

open scoped Classical in
def chosen (t : ℝ) : Finset (Fin b.count) := Finset.univ.filter fun i => b.change t i < 0

def turn (t : ℝ) :=
  b.jumpRate t + b.lineRate t * b.q + ∑ i, min 0 (b.change t i)

def rate (t : ℝ) := b.turn t - b.W * (2 * b.w + 4 * b.q - t * b.W)
def price (t : ℝ) := b.u + t * b.rate t

@[simp] theorem price_zero : b.price 0 = b.u := by simp [price]
@[simp] theorem side_zero : b.side 0 = b.L := by simp [side]

theorem cost_eq (t : ℝ) (I : Finset (Fin b.count)) :
    b.cost t I = b.jumpRate t + b.lineRate t * b.q + ∑ i ∈ I, b.change t i := by
  simp only [cost, variationAt, remaining, change, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem turn_eq (t : ℝ) : b.turn t = b.cost t (b.chosen t) := by
  rw [cost_eq, chosen, Finset.sum_filter]
  unfold turn
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact min_eq_right (by linarith)
  · exact min_eq_left (by linarith)

theorem turn_le (t : ℝ) (I : Finset (Fin b.count)) : b.turn t ≤ b.cost t I := by
  rw [cost_eq, turn]
  refine add_le_add le_rfl ?_
  have h : I = Finset.univ.filter (fun i => i ∈ I) := by ext; simp
  conv_rhs => rw [h, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact min_le_right ..
  · exact min_le_left ..

/-- This comparison allows the set of retained bands to change at every step. -/
theorem turn_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    b.turn s ≤ b.turn t := by
  have hr := b.ramp
  have hw := b.W_pos
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (hst.trans_lt ht)
  have hd : 1 - t ≤ 1 - s := by linarith
  have ht₀ := hs.trans hst
  have hj : b.jumpRate s ≤ b.jumpRate t := by
    unfold jumpRate
    gcongr
  have hl : b.lineRate s ≤ b.lineRate t := by
    unfold lineRate
    gcongr
  refine (b.turn_le s (b.chosen t)).trans ?_
  rw [b.turn_eq t]
  exact add_le_add (mul_le_mul_of_nonneg_right hj (b.variation _))
    (mul_le_mul_of_nonneg_right hl (b.remainder _))

theorem rate_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) :
    b.rate s < b.rate t := by
  unfold rate
  linarith [b.turn_mono hs hst.le ht, mul_pos (sub_pos.mpr hst) (pow_pos b.W_pos 2)]

end Board
end SquarePacking.Finite.Interpolation
