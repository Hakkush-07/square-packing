module

public import SquarePacking.WastedSpace.BelowInteger.CutProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Loss and advance of a tilted block

Subtract the two areas to the left of successive cuts. Old bends cancel,
so only the last bend or pair of bends contributes to the difference.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Deficiency.Coefficients

def primitive (z d h : ℝ) := h ^ 2 / (2 * z * d)

private theorem expand {z d : ℝ} (hz : 0 < z) (hd : 0 < d) (h M : ℝ) :
    primitive z d h = (M * h - M ^ 2 * d / 2) / z + (h - M * d) ^ 2 / (2 * z * d) := by
  unfold primitive
  field_simp
  ring

private theorem ordinary_identity {z d d' h h' κ : ℝ} (hz : 0 < z) (hd : 0 < d) (hd' : 0 < d')
    (M B q w c P : ℝ) (slope : d' = d - z * κ) (bend : κ = q ^ 2 * d / z)
    (step : h' = h + z * (P + c - κ * B)) (start : h - M * d = w - (M - B) * q * d) :
    primitive z d' h' - primitive z d h + κ * B ^ 2 / 2 - M * P =
      M * c + (M - B) * q * w / z + (h' - M * d') ^ 2 / (2 * z * d') - w ^ 2 / (2 * z * d) ∧
    z * P = (M - B) * (q * d - z * κ) + (h' - M * d') - w - z * c := by
  constructor
  · have diff : (M * h' - M ^ 2 * d' / 2) / z - (M * h - M ^ 2 * d / 2) / z +
        κ * B ^ 2 / 2 - M * P = M * c + κ * (M - B) ^ 2 / 2 := by
      rw [step, slope]
      field_simp
      ring
    have corr := Blocks.straight hz hd (M - B) q w
    rw [← bend] at corr
    rw [expand hz hd' h' M, expand hz hd h M, start]
    linarith only [diff,corr]
  rw [step,slope]
  linarith only [start]

private theorem clipped_identity {z d h : ℝ} (hz : 0 < z) (hd : 0 < d)
    (M B q w c x J : ℝ) (start : h = (M * (1 - q) + B * q) * d + w)
    (clip : z * x = q * d * J) :
    primitive z d (h + z * (x + c)) - primitive z d h -
        (q ^ 2 * d / z) * (B * J + J ^ 2 / 2) - M * x * (1 - q) =
      (M * (1 - q) + B * q + q * J) * c + (x + c) * w / d + z * c ^ 2 / (2 * d) := by
  have diff : primitive z d (h + z * (x + c)) - primitive z d h =
      h / d * (x + c) + z * (x + c) ^ 2 / (2 * d) := by
    unfold primitive
    field_simp
    ring
  have eq : x = q * d * J / z := (eq_div_iff hz.ne').mpr (by linarith only [clip])
  have area : (q ^ 2 * d / z) * (B * J + J ^ 2 / 2) = B * x * q + z * x ^ 2 / (2 * d) := by
    rw [eq]
    field_simp
  rw [diff,area,start]
  linarith only [Blocks.truncated hd M B q w c x J clip]

/-- The area at a straight cut, without contributions from earlier bends. -/
def value (χ z s g : ℝ) := primitive z (d z g) (χ + z * s) - χ ^ 2 / (2 * z)

def height (χ z s g : ℝ) := (χ + z * s) / d z g

/-- Includes the vertical allowance for the tilted lower edge. -/
def entry (χ z s g : ℝ) (M B : ℕ) := χ + z * s - (M * a g + B * q g) * d z g

def residual (χ z s g : ℝ) (M B P : ℕ) :=
  χ + z * advance s z g B P - M * d z (g + κ z g)

def loss (χ z s g : ℝ) (M B P : ℕ) :=
  M * pad z g + (M - (B : ℝ)) * q g * entry χ z s g M B / z +
    residual χ z s g M B P ^ 2 / (2 * z * d z (g + κ z g)) -
      entry χ z s g M B ^ 2 / (2 * z * d z g)

def lastLoss (χ z s g : ℝ) (M B P : ℕ) :=
  (M * a g + B * q g + q g * duration z g P) * pad z g +
    (P * pitch g + pad z g) * entry χ z s g M B / d z g +
      z * pad z g ^ 2 / (2 * d z g)

variable {χ z s g : ℝ} {M B P : ℕ}

theorem ordinary_loss (hz : 0 < z) (hd : 0 < d z g) (hn : 0 < d z (g + κ z g))
    (χ s : ℝ) (M B P : ℕ) :
    value χ z (advance s z g B P) (g + κ z g) - value χ z s g +
        κ z g * (B : ℝ) ^ 2 / 2 - M * (P : ℝ) = loss χ z s g M B P ∧
    z * P = (M - (B : ℝ)) * (q g * d z g - z * κ z g) + residual χ z s g M B P -
      entry χ z s g M B - z * pad z g := by
  have h := ordinary_identity (h := χ + z * s) (h' := χ + z * advance s z g B P)
    hz hd hn M B (q g) (entry χ z s g M B) (pad z g) P
    (κ := κ z g) (by unfold d; ring) (bend_eq z g) (by unfold advance; ring)
    (by unfold entry q; ring)
  unfold value loss residual
  exact ⟨by linarith only [h.1],h.2⟩

theorem stop_eq (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (P : ℕ) :
    z * (P * pitch g) = q g * d z g * duration z g P := by
  rw [← Z_mul hz, duration]
  have e := mul_div_cancel₀ (P : ℝ) (Z_pos hz hg hd).ne'
  linear_combination -(z * pitch g) * e

theorem clipped_loss (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (χ s : ℝ) (M B P : ℕ) :
    let J := duration z g P
    value χ z (stop s z g P) g - value χ z s g -
      κ z g * (B * J + J ^ 2 / 2) - M * (P : ℝ) = lastLoss χ z s g M B P := by
  intro J
  have h := clipped_identity (h := χ + z * s) hz hd M B (q g) (entry χ z s g M B)
    (pad z g) (P * pitch g) J (by unfold entry q; ring) (stop_eq hz hg hd _)
  rw [show 1 - q g = a g by unfold q; ring, mul_assoc (M : ℝ) (P * pitch g),
    mul_assoc (P : ℝ), mul_a,mul_one,← bend_eq,
    show χ + z * s + z * (P * pitch g + pad z g) = χ + z * stop s z g P by unfold stop; ring] at h
  unfold value lastLoss
  linarith only [h]

/-- There is room for both bends below the roof in the final block. -/
theorem stop_height (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (roof : required z g M B ≤ χ + z * s)
    (short : (B : ℝ) + duration z g P ≤ M) :
    (B : ℝ) + duration z g P ≤ height χ z (stop s z g P) g := by
  rw [height,le_div_iff₀ hd]
  have m := mul_le_mul_of_nonneg_right short (mul_pos (a_pos g) hd).le
  have h := stop_eq hz hg hd P
  have pp := hg.trans_le (pad_ge hz hg hd)
  have fee : 0 < lift z g := mul_pos hd (mul_pos hg (a_pos g))
  unfold required q at roof
  unfold q at h
  unfold stop
  linarith only [h,roof,fee,m,mul_pos hz pp]

end SquarePacking.WastedSpace.BelowInteger.Block
