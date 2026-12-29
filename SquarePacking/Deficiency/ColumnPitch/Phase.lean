module

public import SquarePacking.Deficiency.ColumnPitch.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One phase for both the physical tiles and the translated rows

The sampled vertical line may be off center. Subtract its common shear
before reading the entry phase. Only the slope oscillation and the
lateral displacement of the tile centers enter the error. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {k n : ℕ} {X x l u m τ b d v : ℝ} {P : Packing (Fin n) k k} {S : Finset (Fin n)}

def drift (m τ d g : ℝ) := g + d + 2 * m * τ

/-- The mesh origin v is at the entry face, a half travel before the
tile center. The integer z locates an entire row of the column. -/
structure Pitch (P : Packing (Fin n) k k) (S : Finset (Fin n)) (l u b v r : ℝ) : Prop where
  fit : ∀ i ∈ S, (P.tile i).center.2 ∈ Icc (l + 1) u → ∃ z : ℤ,
    |(P.tile i).center.2 - (v + z + 1 / 2 + b / 2)| ≤ r
  fill : ∀ z : ℤ, l + 2 ≤ v + z → v + z + 2 ≤ u → ∃ i ∈ S,
    |(P.tile i).center.2 - (v + z + 1 / 2 + b / 2)| ≤ r

namespace Column

variable (D : Column P S X l u m τ b d)
include D

theorem nn : 0 ≤ τ := by linarith only [(abs_nonneg _).trans D.nb]

private theorem shear (hx : x ∈ middle X) {i : Fin n} (hi : i ∈ S) :
    |(x - (P.tile i).center.1) * slope (P.tile i) - (x - X) * b| ≤ d + 2 * m * τ := by
  let q := P.tile i
  rw [show (x - (P.tile i).center.1) * slope (P.tile i) - (x - X) * b =
    (x - q.center.1) * (slope q - b) + (X - q.center.1) * b by dsimp [q]; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_sub_comm X]
  have nb := D.nn.trans D.cap
  linarith only [mul_le_mul (D.core hx hi) (D.near i hi) (abs_nonneg _) (by norm_num),
    mul_le_mul (D.center i hi) D.nb (abs_nonneg _) nb, D.nd]

/-- The phase is fixed before any decision on the translated height
window. No row numbers or phases are assumed of the original tiles. -/
theorem pitch (small : gap P S X l u < 1 / 4) (room : l + 2 ≤ u) :
    ∃ v, Pitch P S l u b v (drift m τ d (gap P S X l u)) := by
  obtain ⟨x, hx, line⟩ := D.section_line
  obtain ⟨w, fit, fill⟩ := line.phase small room
  let v := w - (x - X) * b - b / 2
  have move {i : Fin n} (hi : i ∈ S) {z : ℤ}
      (h : |start (P.tile i) x - (w + z)| ≤ gap P S X l u) :
      |(P.tile i).center.2 - (v + z + 1 / 2 + b / 2)| ≤ drift m τ d (gap P S X l u) := by
    rw [show (P.tile i).center.2 - (v + z + 1 / 2 + b / 2) =
      (start (P.tile i) x - (w + z)) -
        ((x - (P.tile i).center.1) * slope (P.tile i) - (x - X) * b) by
          unfold start v; ring]
    exact (abs_sub ..).trans ((add_le_add h (D.shear hx hi)).trans_eq
      (by unfold drift; ring))
  refine ⟨v, ?_, ?_⟩
  · intro i hi hy
    obtain ⟨bot, top⟩ := hy
    obtain ⟨left, right⟩ := abs_le.mp (start_shift (D.tiny hi) (D.core hx hi))
    have e := D.tiny hi
    obtain ⟨z, hz⟩ := fit i hi ⟨by linarith, by linarith⟩
    exact ⟨z, move hi hz⟩
  · intro z bot top
    have nb := D.nn
    have sb := D.nb
    have sm := D.cap.trans D.small
    have sh := mul_le_mul (center_range hx) sb (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at sh
    obtain ⟨p, q⟩ := abs_le.mp sh
    obtain ⟨c, e⟩ := abs_le.mp sb
    unfold v at bot top
    obtain ⟨i, hi, h⟩ := fill z (by linarith) (by linarith)
    exact ⟨i, hi, move hi h⟩

end Column

end SquarePacking.Deficiency.ColumnPitch
