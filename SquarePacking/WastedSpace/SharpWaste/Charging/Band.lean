module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GridPair
public import SquarePacking.WastedSpace.SharpWaste.Charging.ChordRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Padded integer indices for a complete interface

Use the nominal grid for sampling the weight.  Its first and last
values vanish, so the cyclic shift is just finite summation by parts.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {a D h M L : ℝ} {i j k : ℤ} {w : ℝ → ℝ}

structure Band (a D h : ℝ) (i j : ℤ) : Prop where
  order : i ≤ j
  first : h + i ∈ Icc (a + 5) (a + 6)
  last : h + j ∈ Icc (a + D - 6) (a + D - 5)

theorem band_exists (a h : ℝ) (wide : 12 ≤ D) : ∃ i j, Band a D h i j := by
  let i := ⌈a + 5 - h⌉
  let j := ⌊a + D - 5 - h⌋
  have ai : (i : ℝ) < a + 5 - h + 1 := Int.ceil_lt_add_one _
  have aj : a + D - 5 - h < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have ij : (i : ℝ) ≤ j := by linarith
  exact ⟨i,j,by exact_mod_cast ij,
    ⟨by linarith [show a + 5 - h ≤ (i : ℝ) from Int.le_ceil _], by linarith⟩,
    ⟨by linarith, by linarith [show (j : ℝ) ≤ a + D - 5 - h from Int.floor_le _]⟩⟩

namespace Band

def shift (i j : ℤ) : Equiv.Perm ℤ where
  toFun k := if i ≤ k ∧ k ≤ j then if k = i then j else k-1 else k
  invFun k := if i ≤ k ∧ k ≤ j then if k = j then i else k+1 else k
  left_inv k := by dsimp only; split_ifs <;> omega
  right_inv k := by dsimp only; split_ifs <;> omega

variable (T : Band a D h i j)

theorem prev (hk : k ∈ Finset.Icc i j) :
    shift i j k = if k = i then j else k-1 := ite_eq_left (Finset.mem_Icc.mp hk)

theorem next (hk : k ∈ Finset.Icc i j) :
    (shift i j).symm k = if k = j then i else k+1 := ite_eq_left (Finset.mem_Icc.mp hk)

theorem forward (hk : k ∈ Finset.Icc i j) : shift i j k ∈ Finset.Icc i j := by
  rw [prev hk]
  simp only [Finset.mem_Icc] at hk ⊢
  split <;> omega

theorem back (hk : k ∈ Finset.Icc i j) : (shift i j).symm k ∈ Finset.Icc i j := by
  rw [next hk]
  simp only [Finset.mem_Icc] at hk ⊢
  split <;> omega

include T

theorem bounds (hk : k ∈ Finset.Icc i j) : h + k ∈ Icc (a + 5) (a + D - 5) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
  exact ⟨T.first.1.trans (by gcongr), le_trans (by gcongr) T.last.2⟩

theorem size : ((Finset.Icc i j).card : ℝ) = j + 1 - (i : ℝ) := by
  rw [Int.card_Icc, ← Int.cast_natCast, Int.ofNat_toNat, max_eq_left (by
    have := T.order; omega)]
  push_cast
  rfl

theorem count : ((Finset.Icc i j).card : ℝ) ≤ D := by
  rw [T.size]
  linarith [T.first.1,T.last.2]

theorem first_zero (W : Padded w D M L) : w (h + i - a) = 0 :=
  W.zero _ (fun u => by linarith [u.1,T.first.2])

theorem increment (W : Padded w D M L) (hk : k ∈ Finset.Icc i j) :
    |w (h + (shift i j).symm k - a) - w (h + k - a)| ≤ L := by
  rw [next hk]
  split
  · subst k
    rw [T.first_zero W, W.zero (h + j - a) (fun u => by linarith [u.2,T.last.1]),
      sub_zero, abs_zero]
    exact W.nonneg
  apply W.slow
  push_cast
  exact abs_le.mpr (by constructor <;> linarith)

end Band

end SquarePacking.WastedSpace.SharpWaste.Charging
