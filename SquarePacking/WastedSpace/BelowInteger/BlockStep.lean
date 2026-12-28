module

public import SquarePacking.WastedSpace.BelowInteger.Starts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Full advances and the last rounded width

Every full proposal, including its padding, fits within the width
allowed by the clipping condition. Thus on crossing the target the
last column count is simply the floor of the remaining distance.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.BelowInteger.Block

variable {χ z s g U T : ℝ} {j M B P : ℕ}

theorem rate_eq (hz : 0 < z) (g : ℝ) : q g * d z g - z * κ z g = z * Z z g := by
  unfold κ
  linarith only [Z_mul hz g]

def progress (z g U : ℝ) (j : ℕ) :=
  (j * d z g * a g - (lift z g + q g * d z g)) / z - pad z g - 1 - κ z g * U

theorem Ready.nonneg (h : Ready χ z s g j M B) (hg : 0 < g) (hd : 0 < d z g) :
    0 ≤ entry χ z s g M B := by
  have roof := h.roof
  unfold required lift at roof
  unfold entry
  linarith only [roof,mul_pos hd (mul_pos hg (a_pos g))]

theorem Ready.proposal (h : Ready χ z s g j M B)
    (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (hn : 0 < d z (g + κ z g))
    (cap : (M : ℝ) ≤ U) (pos : 0 ≤ progress z g U j) :
    ∃ P : ℕ, -z ≤ residual χ z s g M B P ∧ residual χ z s g M B P ≤ 0 ∧
      progress z g U j ≤ advance s z g B P - s ∧
      (P : ℝ) + pad z g ≤ (M - (B : ℝ)) * Z z g := by
  let t := (M - (B : ℝ)) * Z z g - entry χ z s g M B / z - pad z g
  have hk := bend_pos hz hg hd
  have nn := Nat.cast_nonneg (α := ℝ) B
  have up : (B : ℝ) ≤ U := (Nat.cast_le.mpr (h.start_lt hg hd).le).trans cap
  have eq : Z z g * z = q g * d z g * a g := by
    rw [← Z_mul hz]
    rw [mul_assoc, mul_assoc z, mul_a, mul_one]
  have room : (j : ℝ) ≤ (M - (B : ℝ)) * q g := by
    linarith only [h.room hd,mul_pos hg (a_pos g)]
  have big : (j * d z g * a g - (lift z g + q g * d z g)) / z ≤
      (M - (B : ℝ)) * Z z g - entry χ z s g M B / z := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hz,mul_assoc _ (Z z g),eq]
    linarith only [mul_le_mul_of_nonneg_right room (mul_pos hd (a_pos g)).le,h.slack]
  have aux : progress z g U j + 1 + κ z g * U ≤ t := by
    unfold progress t
    linarith only [big]
  have pt : 0 ≤ t := by linarith only [pos,aux,mul_nonneg hk.le (nn.trans up)]
  let P := ⌊t⌋₊
  have below : (P : ℝ) ≤ t := Nat.floor_le pt
  have above : t < (P : ℝ) + 1 := Nat.lt_floor_add_one _
  have diff : residual χ z s g M B P = z * (P - t) := by
    have step := (ordinary_loss hz hd hn χ s M B P).2
    rw [rate_eq hz] at step
    unfold t
    linarith only [step,mul_div_cancel₀ (entry χ z s g M B) hz.ne']
  refine ⟨P,?_,?_,?_,?_⟩
  · rw [diff]
    linarith only [mul_lt_mul_of_pos_left above hz]
  · rw [diff]
    exact mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr below)
  · unfold advance
    linarith only [aux,above,pad_ge hz hg hd,hg,mul_le_mul_of_nonneg_left up hk.le]
  unfold t at below
  linarith only [below,div_nonneg (h.nonneg hg hd) hz.le]

theorem final_width (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (cap : (M : ℝ) ≤ U) (reach : (P : ℝ) + pad z g ≤ (M - (B : ℝ)) * Z z g)
    (before : s ≤ T) (past : T < advance s z g B P) :
    let n := ⌊T - s⌋₊
    (B : ℝ) + duration z g n ≤ M ∧
    T - 1 ≤ stop s z g n ∧ stop s z g n ≤ T + κ z g * U + pad z g := by
  intro n
  have hk := bend_pos hz hg hd
  have pZ := Z_pos hz hg hd
  have nn := Nat.cast_nonneg (α := ℝ) B
  have below : (n : ℝ) ≤ T - s := Nat.floor_le (sub_nonneg.mpr before)
  have above : T - s < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have bound : duration z g n ≤ M - (B : ℝ) := by
    apply (div_le_iff₀ pZ).mpr
    unfold advance at past
    linarith only [below,past,reach,mul_nonneg hk.le nn]
  have delta : stop s z g n = s + n + pad z g + κ z g * duration z g n := by
    rw [duration_mul hz hg hd]
    unfold stop
    ring
  rw [delta]
  have pos : 0 ≤ duration z g n := div_nonneg (Nat.cast_nonneg n) pZ.le
  refine ⟨by linarith only [bound],?_,?_⟩
  · linarith only [above,mul_nonneg hk.le pos,pad_ge hz hg hd,hg]
  linarith only [below,mul_le_mul_of_nonneg_left
    (bound.trans (show M - (B : ℝ) ≤ U by linarith only [cap,nn])) hk.le]

end SquarePacking.WastedSpace.BelowInteger.Block
