module

public import SquarePacking.WastedSpace.BelowInteger.Cuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilted columns in a negative-tilt block -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Deficiency.Coefficients.Blocks

variable {s g z χ : ℝ} {B M P i j J : ℕ} {X : ℝ → ℝ} {p : Point}

private theorem start_bounds {u : ℝ} (hu : 0 < u) (h : start M B u i < M) :
    let b := (start M B u i : ℝ)
    (B : ℝ) ≤ b ∧ (b - B) * u ≤ i ∧ (i : ℝ) < (b - B + 1) * u := by
  unfold start at h ⊢
  rw [min_eq_right (by omega : B + ⌊(i : ℝ) / u⌋₊ ≤ M)]
  push_cast
  have floor := Nat.floor_le (by positivity : 0 ≤ (i : ℝ) / u)
  have ceil := Nat.lt_floor_add_one ((i : ℝ) / u)
  refine ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),?_,?_⟩
  · linarith only [(le_div_iff₀ hu).mp floor]
  · linarith only [(div_lt_iff₀ hu).mp ceil]

/-- Each tilted tile stays in its own ξ cell, above the starting
height and below the top of the column. -/
theorem column_bounds (hg : 0 < g) (hj : J ≤ j) (jm : j < M)
    (h : p ∈ (tilted g s J i j).openTile) :
    s + i * pitch g < p.1 - g * p.2 ∧ p.1 - g * p.2 < s + (i + 1) * pitch g ∧
    (J : ℝ) < p.2 ∧ p.2 < M * a g + J * q g + g * a g := by
  obtain ⟨u,v,pu,hu,pv,hv,x,y⟩ := tilted_coords h
  have jj : (J : ℝ) ≤ j := by exact_mod_cast hj
  have mm : (j : ℝ) + 1 ≤ M := by exact_mod_cast jm
  rw [x,y]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_pos pu (pitch_pos g)]
  · linarith only [mul_lt_mul_of_pos_right hu (pitch_pos g)]
  · have h₁ : 0 < (j : ℝ) - J + v := by linarith
    linarith only [mul_pos h₁ (a_pos g),mul_pos (sub_pos.mpr hu) (mul_pos hg (a_pos g))]
  · unfold q
    linarith only [mul_lt_mul_of_pos_right
      (show (j : ℝ) + v < M by linarith) (a_pos g),mul_pos pu (mul_pos hg (a_pos g))]

theorem column_inside (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (cut : Rising X s g B) (roof : required z g M B ≤ χ + z * s)
    (ip : i < P) (jm : j < M) (on : start M B (Z z g) i ≤ j)
    (h : p ∈ (tilted g s (start M B (Z z g) i) i j).openTile) :
    p ∈ region χ z X (clipped X z g B P) := by
  let J := start M B (Z z g) i
  have pZ := Z_pos hz hg hd
  obtain ⟨bj,lo,hi⟩ := start_bounds pZ (on.trans_lt jm)
  obtain ⟨left,right,bottom,top⟩ := column_bounds hg on jm h
  have by' : (B : ℝ) ≤ p.2 := bj.trans bottom.le
  have eq := cut.line by'
  have ip' : (i : ℝ) + 1 ≤ P := by exact_mod_cast ip
  refine ⟨(Nat.cast_nonneg J).trans_lt bottom,?_,?_,?_⟩
  · have step := mul_le_mul_of_nonneg_right lo (mul_pos hz (pitch_pos g)).le
    rw [mul_assoc, Z_mul hz] at step
    have cost := mul_lt_mul_of_pos_left top hd
    have high := mul_lt_mul_of_pos_left left hz
    unfold required lift at roof
    have slope : d z g * p.2 = p.2 - z * g * p.2 := by unfold d; ring
    linarith only [step,cost,high,roof,slope]
  · linarith only [eq,left,mul_nonneg (Nat.cast_nonneg i) (pitch_pos g).le]
  · apply clearance hz hg hd ip'
    · rw [max_eq_left (sub_nonneg.mpr by')]
      linarith only [hi,mul_lt_mul_of_pos_right bottom pZ]
    · linarith only [eq,right,ip',hg]

end SquarePacking.WastedSpace.BelowInteger.Block
