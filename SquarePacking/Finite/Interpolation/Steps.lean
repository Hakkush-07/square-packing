module

public import SquarePacking.Finite.Interpolation.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interpolation without a search

The secant in the mass variable gives a strictly admissible new parameter.
In the side variable a separate secant gives the simpler affine formula.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.Interpolation.Board

variable (b : Board) {n s t : ℝ}

theorem beta_pos : 0 < b.beta := div_pos (by norm_num) b.ramp

theorem side_lt (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) : b.side t < b.side s := by
  have ht₀ := hs.trans hst.le
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (hst.trans ht)
  have hb := b.beta_pos
  have hW := b.W_pos
  have hn : 0 < b.L - t * b.W := by nlinarith [b.W_lt]
  have hd : 1 + b.beta * s / (1 - s) ≤ 1 + b.beta * t / (1 - t) := by gcongr
  exact (div_le_div_of_nonneg_left hn.le (by positivity) hd).trans_lt
    (div_lt_div_of_pos_right (by nlinarith) (by positivity))

/-- The per-unit loss is increasing when the ramp is wide enough. -/
private def loss (t : ℝ) :=
  (b.W * (1 - t) + b.L * b.beta) / (1 - t + b.beta * t)

private theorem side_eq (hs : 0 ≤ s) (hs' : s < 1) : b.side s = b.L - s * b.loss s := by
  have h := sub_pos.mpr hs'
  have hβ := b.beta_pos
  unfold side loss
  field_simp
  ring

/-- Sufficient for the affine formula. The default ramp r = 7(w-1.416)/16
satisfies this as soon as w ≥ 2.4. -/
def Wide := b.W ≤ (1 - b.beta) * b.L

theorem wide_of_ratio (hw : 2.4 ≤ b.w) (hr : b.r = (7 / 16) * (b.w - 1.416)) :
    b.Wide := by
  have h : b.beta ≤ 1 / 4 := (div_le_iff₀ b.ramp).mpr (by linarith)
  unfold Wide
  nlinarith [b.core, b.span]

theorem chord (wide : b.Wide) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    b.L - s / t * (b.L - b.side t) ≤ b.side s := by
  have ht₀ := hs.trans hst
  have hβ := b.beta_pos
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (hst.trans_lt ht)
  have hl : b.loss s ≤ b.loss t := by
    unfold loss
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hst)) (sub_nonneg.mpr wide)]
  rw [b.side_eq hs (hst.trans_lt ht), b.side_eq ht₀ ht]
  rcases ht₀.eq_or_lt with hz | hz
  · have : s = 0 := le_antisymm (hst.trans_eq hz.symm) hs
    simp [this]
  have he : s / t * (b.L - (b.L - t * b.loss t)) = s * b.loss t := by
    field_simp
    ring
  rw [he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl hs) _

def step (n t : ℝ) := t * ((b.u - n) / (b.u - b.price t))

def iterate (n t : ℝ) : ℕ → ℝ
  | 0 => t
  | i + 1 => b.step n (iterate n t i)

/-- A strict price inequality survives every step, even across switches
of the optimal band set. -/
theorem improve (ht : 0 < t) (ht' : t < 1) (hn : b.price t < n) (hu : n < b.u) :
    0 < b.step n t ∧ b.step n t < t ∧ b.price (b.step n t) < n := by
  have h := sub_pos.mpr (hn.trans hu)
  have hp := sub_pos.mpr hu
  have hz : 0 < b.step n t := mul_pos ht (div_pos hp h)
  have hzt : b.step n t < t :=
    mul_lt_of_lt_one_right ht ((div_lt_one h).mpr (by linarith))
  refine ⟨hz, hzt, ?_⟩
  have he : b.u + b.step n t * b.rate t = n := by
    unfold step
    field_simp
    rw [price]
    ring
  exact (add_lt_add_right (mul_lt_mul_of_pos_left (b.rate_lt hz.le hzt ht') hz) b.u).trans_eq he

theorem iterate_spec (ht : 0 < t) (ht' : t < 1) (hn : b.price t < n) (hu : n < b.u)
    (i : ℕ) : 0 < b.iterate n t i ∧ b.iterate n t i ≤ t ∧ b.price (b.iterate n t i) < n := by
  induction i with
  | zero => exact ⟨ht, le_rfl, hn⟩
  | succ i ih =>
    obtain ⟨hp, hl, hc⟩ := b.improve ih.1 (ih.2.1.trans_lt ht') ih.2.2 hu
    exact ⟨hp, hl.le.trans ih.2.1, hc⟩

theorem iterate_gain (ht : 0 < t) (ht' : t < 1) (hn : b.price t < n) (hu : n < b.u)
    (i : ℕ) : b.side (b.iterate n t i) < b.side (b.iterate n t (i + 1)) := by
  obtain ⟨hp, hl, hc⟩ := b.iterate_spec ht ht' hn hu i
  obtain ⟨hz, hzt, _⟩ := b.improve hp (hl.trans_lt ht') hc hu
  exact b.side_lt hz.le hzt (hl.trans_lt ht')

end SquarePacking.Finite.Interpolation.Board
