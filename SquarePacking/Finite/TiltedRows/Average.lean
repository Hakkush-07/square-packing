module

public import SquarePacking.Finite.TiltedRows.Join
import SquarePacking.Finite.Goebel.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the two cap lifts together

As one lift increases the other decreases. Each column contributes two
floors whose sum is bounded below by a translated lattice count minus one.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.TiltedRows

open Real WastedSpace.Staircase Goebel.Bands

private theorem column {z Y t : ℝ} :
    (positions (-(Y + z)) z t).card ≤ ⌊t + z⌋₊ + ⌊Y - t + z⌋₊ + 1 := by
  rw [positions, Int.card_Ioc, Int.toNat_le]
  have a : ⌊z + t⌋ ≤ (⌊t + z⌋₊ : ℤ) := by
    have h : ⌊z + t⌋ < (⌊t + z⌋₊ : ℤ) + 1 := by
      exact_mod_cast (show (↑⌊z + t⌋ : ℝ) < ↑⌊t + z⌋₊ + 1 by
        linarith only [Int.floor_le (z + t), Nat.lt_floor_add_one (t + z)])
    omega
  have b : -⌊-(Y + z) + t⌋ ≤ (⌊Y - t + z⌋₊ : ℤ) + 1 := by
    have : -(↑⌊-(Y + z) + t⌋ : ℝ) < ↑⌊Y - t + z⌋₊ + 1 + 1 := by
      linarith only [Int.lt_floor_add_one (-(Y + z) + t), Nat.lt_floor_add_one (Y - t + z)]
    have ineq : -⌊-(Y + z) + t⌋ < (⌊Y - t + z⌋₊ : ℤ) + 1 + 1 := by exact_mod_cast this
    omega
  omega

theorem cap_average (b : ℕ) {c : ℝ} (hc : 0 < c) (s Y : ℝ) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      b * (Y - 1 + 2 * (b + 1 : ℝ) * s - (b + 1 : ℝ) * s / c) ≤
        (cap b c s t : ℝ) + cap b c s (Y - t) := by
  let z := rise b c s
  obtain ⟨t,ht,mean⟩ := average b (fun i => -(Y + z i)) z
  have total (l : ℕ) : ∑ i ∈ Finset.range l, (z i - -(Y + z i)) =
      l * Y + (2 * l * ((b : ℝ) + 1) * c - l * (l + 1 : ℝ)) * s / c := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      unfold z rise
      push_cast
      ring
  have le := mean.trans (Finset.sum_le_sum (fun i _ =>
    (Nat.cast_le (α := ℝ)).mpr (column (Y := Y) (t := t) (z := z i))))
  rw [total] at le
  simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at le
  refine ⟨t,ht,?_⟩
  unfold cap
  rw [Nat.cast_sum, Nat.cast_sum]
  unfold z at le
  field_simp at le ⊢
  linarith only [le]

/-- Guaranteed gain after averaging. -/
def meanGain (b : ℕ) (q c s h : ℝ) :=
  (q - (1 - h) - ((b : ℝ) + 1) * s - c) * (h - s) - b * (1 - h) * (1 + s / c)

private theorem count_identity {b q c s h R : ℝ} (hc : 0 < c) (unit : c ^ 2 + s ^ 2 = 1)
    (w : (b + 1) * c + s = b + h) :
    let Y := q + h - ((b + 1) * s + c) - (R - 1) / c
    (b + 1) * R + b * (Y - 1 + 2 * (b + 1) * s - (b + 1) * s / c) - b * q =
      (h - s) * R / c - b * (1 - h) * (1 + s / c) := by
  intro Y
  have he : h = (b + 1) * c + s - b := by linarith
  unfold Y
  rw [he]
  field_simp
  linear_combination -b * unit

theorem mean_strip {b q : ℕ} {c s h : ℝ} (hc : 0 < c) (hs : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (w : width b c s = b + h) (hp : s ≤ h)
    (length : (b + 1 : ℝ) * s + c + 1 ≤ q + h) :
    Strip {0, arccos c} b q h (meanGain b q c s h) := by
  let H := (b + 1 : ℝ) * s + c
  let X := c * (q + h - H - 1)
  let R := ⌊X⌋₊ + 1
  let Y := q + h - H - ((R : ℝ) - 1) / c
  have xp : 0 ≤ X := mul_nonneg hc.le (by unfold H; linarith)
  have more : X < (R : ℝ) := by simpa [R] using Nat.lt_floor_add_one X
  have space : 1 ≤ Y := by
    unfold Y
    rw [le_sub_comm, div_le_iff₀ hc]
    simp only [R, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact (Nat.floor_le xp).trans_eq (mul_comm ..)
  obtain ⟨t, ht, bound⟩ := cap_average b hc s Y
  have size : (R : ℝ) ≤ room b c s (q + h) t (Y - t) := by
    have eq : (R : ℝ) - 1 = (q + h - H - Y) * c := by
      unfold Y
      rw [sub_sub_cancel, div_mul_cancel₀ _ hc.ne']
    unfold H at eq
    unfold room
    linarith only [unit, eq]
  unfold width at w
  have fit := strip (A := {0, arccos c}) (by simp) (by simp) hc hs unit (by linarith)
    ht.1 (sub_nonneg.mpr (ht.2.le.trans space)) (by unfold R; omega) size
  unfold Strip
  rw [← show width b c s = _ from w]
  apply fit.lower
  have id := count_identity (b := b) (q := q) (R := R) hc unit w
  have rate : (q - (1 - h) - ((b : ℝ) + 1) * s - c) * (h - s) ≤ (h - s) * R / c := by
    apply (le_div_iff₀ hc).mpr
    unfold X H at more
    linarith only [mul_le_mul_of_nonneg_left more.le (sub_nonneg.mpr hp)]
  unfold meanGain
  unfold Y H at bound
  linarith only [bound, id, rate]

end SquarePacking.TiltedRows
