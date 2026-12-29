module

public import SquarePacking.WastedSpace.SharpWaste.LongSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exterior interval for every wall

The initial section has integer phase. A step of length at most 1/e²
from any sampled section, including the two exterior sections, still
has room for every fixed flatness radius once e is small. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

def left (e : ℝ) : ℝ := ⌊-10 - 11 / e ^ 2⌋

def right (L e : ℝ) : ℝ := L + 10 + 11 / e ^ 2

theorem horizon {L : ℝ} (hl : 0 ≤ L) (e : ℝ) :
    left e ≤ -1 ∧ gridPhase (left e) = 1 ∧ 0 ≤ right L e ∧ left e + 5 ≤ right L e ∧
    Icc (-10 : ℝ) (L + 10) ⊆ Icc (left e) (right L e) := by
  have bound : left e ≤ -10 - 11 / e ^ 2 := Int.floor_le _
  have nn : 0 ≤ 11 / e ^ 2 := by positivity
  unfold right
  exact ⟨by linarith, gridPhase_intCast _, by linarith, by linarith,
    Icc_subset_Icc (by linarith) (by linarith)⟩

theorem padding {L e Y x t : ℝ} (pe : 0 < e) (small : Y * e ≤ 1)
    (hx : x ∈ Icc (-10) (L + 10)) (near : |t - x| ≤ 1 / e ^ 2) :
    Icc (t - 10 * Y / e) (t + 10 * Y / e) ⊆ Icc (left e) (right L e) := by
  have bound : left e ≤ -10 - 11 / e ^ 2 := Int.floor_le _
  have room : 1 / e ^ 2 + 10 * Y / e ≤ 11 / e ^ 2 := by
    field_simp
    linarith
  unfold right
  exact Icc_subset_Icc (by linarith [(abs_le.mp near).1, hx.1])
    (by linarith [(abs_le.mp near).2, hx.2])

theorem pad_at {L e Y x : ℝ} (pe : 0 < e) (small : Y * e ≤ 1)
    (hx : x ∈ Icc (-10) (L + 10)) :
    Icc (x - 10 * Y / e) (x + 10 * Y / e) ⊆ Icc (left e) (right L e) :=
  padding pe small hx (by rw [sub_self, abs_zero]; positivity)

end SquarePacking.Deficiency.WallEndpoints
