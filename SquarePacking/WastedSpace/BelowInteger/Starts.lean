module

public import SquarePacking.WastedSpace.BelowInteger.BlockLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing integer starts without matching the first intercept

Keep a fixed increment j throughout the run. The initial height is rounded
up in units of d, then j is rounded down with two units of slack. At later
steps the old start is still feasible, so choosing the largest feasible
start automatically preserves the order of the bends.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.BelowInteger.Block

variable {χ z s g : ℝ} {j M B P : ℕ}

/-- At B the tilted column fits. The upper inequality records the intercept
left by the previous step, and the last inequality bounds the rounding cost. -/
structure Ready (χ z s g : ℝ) (j M B : ℕ) : Prop where
  roof : required z g M B ≤ χ + z * s
  previous : χ + z * s ≤ (M - (j : ℝ)) * d z g
  slack : entry χ z s g M B ≤ lift z g + q g * d z g

theorem choose_start (hg : 0 < g) (hd : 0 < d z g)
    (roof : required z g M B ≤ χ + z * s)
    (previous : χ + z * s ≤ (M - (j : ℝ)) * d z g) :
    ∃ B' : ℕ, B ≤ B' ∧ Ready χ z s g j M B' := by
  let t := (χ + z * s - required z g M 0) / (q g * d z g)
  have pos := mul_pos (q_pos hg) hd
  have le : (B : ℝ) ≤ t := by
    apply (le_div_iff₀ pos).mpr
    unfold required at roof ⊢
    push_cast
    linarith only [roof]
  have near := (mul_le_mul_of_nonneg_right
    (Nat.floor_le ((Nat.cast_nonneg B).trans le)) pos.le)
  have upper := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) pos
  have eq : t * (q g * d z g) = χ + z * s - required z g M 0 := div_mul_cancel₀ _ pos.ne'
  refine ⟨⌊t⌋₊,Nat.le_floor le,⟨?_,previous,?_⟩⟩
  · unfold required at eq ⊢
    push_cast at eq
    linarith only [near,eq]
  unfold required at eq
  push_cast at eq
  unfold entry
  linarith only [upper,eq]

/-- The initial rounding needs no prescribed sign for the fractional
part of the end intercept. -/
theorem first_start (hg : 0 < g) (hd : 0 < d z g)
    (pos : 0 ≤ χ + z * s) :
    let m := ⌈(χ + z * s) / d z g⌉₊
    let j := ⌊m * q g - 2⌋₊
    2 ≤ m * q g → ∃ B, Ready χ z s g j (m + j) B := by
  intro m j big
  have nn := div_nonneg pos hd.le
  have le : χ + z * s ≤ (m : ℝ) * d z g := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have lt : ((m : ℝ) - 1) * d z g < χ + z * s :=
    (lt_div_iff₀ hd).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one nn))
  have gap : (j : ℝ) ≤ m * q g - 2 := Nat.floor_le (sub_nonneg.mpr big)
  have small : g * a g ≤ 1 := by
    have high : g < pitch g := by
      nlinarith only [pitch_sq g,hg,pitch_pos g]
    exact (mul_le_mul_of_nonneg_right high.le (a_pos g).le).trans_eq (mul_a _)
  have fit : required z g (m+j) 0 ≤ χ + z * s := by
    have room : (m + (j : ℝ)) * a g + g * a g ≤ m - 1 := by
      unfold q at gap
      have le := mul_nonneg (Nat.cast_nonneg j) (q_pos hg).le
      unfold q at le
      linarith only [gap,small,le]
    unfold required lift
    push_cast
    linarith only [lt,mul_le_mul_of_nonneg_right room hd.le]
  exact (choose_start (j := j) hg hd fit (by push_cast; linarith only [le])).imp
    fun _ a => a.2

theorem Ready.room (h : Ready χ z s g j M B) (hd : 0 < d z g) :
    (j : ℝ) + g * a g ≤ (M - (B : ℝ)) * q g := by
  have bound := h.roof.trans h.previous
  unfold required lift at bound
  apply le_of_mul_le_mul_right _ hd
  unfold q at bound ⊢
  linarith only [bound]

theorem Ready.start_lt (h : Ready χ z s g j M B) (hg : 0 < g) (hd : 0 < d z g) : B < M := by
  have p := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j)
    (mul_pos hg (a_pos g))).trans_le (h.room hd)
  exact_mod_cast sub_pos.mp (pos_of_mul_pos_left p (q_pos hg).le)

theorem Ready.next_start (h : Ready χ z s g j M B) (hz : 0 < z) (hg : 0 < g)
    (hd : 0 < d z g) (hn : 0 < d z (g + κ z g))
    (budget : z ≤ (j * q (g + κ z g) - κ z g) * d z (g + κ z g))
    (low : -z ≤ residual χ z s g M B P) (high : residual χ z s g M B P ≤ 0) :
    ∃ B' : ℕ, B ≤ B' ∧ Ready χ z (advance s z g B P) (g + κ z g) j (M + j) B' := by
  let f := g + κ z g
  have hk := bend_pos hz hg hd
  have pf : 0 < f := add_pos hg hk
  have le : a f ≤ a g := by
    apply one_div_le_one_div_of_le (pitch_pos g)
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl (pow_le_pow_left₀ hg.le (le_add_of_nonneg_right hk.le) 2)
  have step : f * a f ≤ g * a g + κ z g := by
    have sm := q_pos pf
    unfold q at sm
    unfold f
    linarith only [mul_le_mul_of_nonneg_left le hg.le,
      mul_le_mul_of_nonneg_left (show a f ≤ 1 by linarith) hk.le]
  have nn : 0 ≤ (M : ℝ) - B := sub_nonneg.mpr (Nat.cast_le.mpr (h.start_lt hg hd).le)
  have need : ((M : ℝ) + j) * a f + B * q f + f * a f ≤ M - (j * q f - κ z g) := by
    have before := h.room hd
    unfold q at before ⊢
    linarith only [step,before,mul_le_mul_of_nonneg_left le nn]
  apply choose_start pf hn
  · unfold required lift
    unfold residual at low
    push_cast
    linarith only [budget,low,mul_le_mul_of_nonneg_right need hn.le]
  unfold residual at high
  push_cast
  linarith only [high]

end SquarePacking.WastedSpace.BelowInteger.Block
