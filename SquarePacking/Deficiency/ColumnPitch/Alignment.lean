module

public import SquarePacking.Deficiency.ColumnPitch.Band
public import SquarePacking.Deficiency.ColumnPitch.Totals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Input (O9) and the largest inclination in each column -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover WastedSpace.SharpWaste

variable {n k j : ℕ} {P : Packing (Fin n) k k} {l u B δ C : ℝ} {col : Fin n → ℕ}

/-- The column assignment and (O9), with one unit of spare height
for every tile that could meet a tested line. -/
structure Aligned (P : Packing (Fin n) k k) (l u B : ℝ) (col : Fin n → ℕ) : Prop where
  bottom : 0 ≤ l
  top : u ≤ k
  index : ∀ i, (P.tile i).center.2 ∈ Icc (l - 1) (u + 1) → col i < k
  nn : 0 ≤ B
  small : B ≤ 1 / 16
  sum : ∀ j < k, (∑ i ∈ group P l u col j,
    (|(P.tile i).center.1 - (j + 1 / 2 : ℝ)| + (P.tile i).inclination)) ≤ B

/-- Take a signed angle of largest magnitude, with value zero for
an empty column. This choice is independent of the comparison path. -/
structure Peaks (P : Packing (Fin n) k k) (l u : ℝ) (col : Fin n → ℕ) (b : ℕ → ℝ) : Prop where
  cap : ∀ j, ∀ i ∈ group P l u col j, (P.tile i).inclination ≤ |b j|
  witness : ∀ j, (b j = 0 ∧ group P l u col j = ∅) ∨
    ∃ i ∈ group P l u col j, b j = (P.tile i).signedAngle

theorem peaks (P : Packing (Fin n) k k) (l u : ℝ) (col : Fin n → ℕ) :
    ∃ b, Peaks P l u col b := by
  have point (S : Finset (Fin n)) : ∃ t : ℝ, (∀ i ∈ S, (P.tile i).inclination ≤ |t|) ∧
      ((t = 0 ∧ S = ∅) ∨ ∃ i ∈ S, t = (P.tile i).signedAngle) := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨i, hi, big⟩ := S.exists_max_image (fun i => (P.tile i).inclination) hs
    exact ⟨(P.tile i).signedAngle, fun j hj => (big j hj).trans_eq
      (P.tile i).abs_signedAngle.symm, Or.inr ⟨i, hi, rfl⟩⟩
  choose b cap witness using fun j => point (group P l u col j)
  exact ⟨b, cap, witness⟩

namespace Aligned

variable (D : Aligned P l u B col)
include D

theorem individual (hj : j < k) {i : Fin n} (hi : i ∈ group P l u col j) :
    |(P.tile i).center.1 - (j + 1 / 2 : ℝ)| + (P.tile i).inclination ≤ B :=
  (Finset.single_le_sum (f := fun i =>
    |(P.tile i).center.1 - (j + 1 / 2 : ℝ)| + (P.tile i).inclination)
    (fun i _ => add_nonneg (abs_nonneg _) (P.tile i).inclination_nonneg) hi).trans (D.sum j hj)

theorem cap {b : ℕ → ℝ} (peak : Peaks P l u col b) (hj : j < k) : |b j| ≤ B := by
  rcases peak.witness j with ⟨zero, _⟩ | ⟨i, hi, eq⟩
  · rw [zero, abs_zero]; exact D.nn
  rw [eq, UnitSquare.abs_signedAngle]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (D.individual hj hi)

theorem compare (lines : OnLines P l u δ C) (low : B ≤ δ / 2)
    (hj : j < k) {i : Fin n} (hi : i ∈ group P l u col j)
    {x y : ℝ} (hx : x ∈ half j) (hy : y ∈ buffer l u) :
    |(P.tile i).signedAngle - signedField P.pinwheelCompletion δ (x, y)| ≤
      C * lineCost P l u x := by
  have t : (P.tile i).inclination ≤ B :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (D.individual hj hi)
  apply lines i (Finset.mem_filter.mp hi).2.1 (t.trans D.small) (t.trans low) x _ y hy
  apply (abs_sub_le _ (j + 1 / 2 : ℝ) _).trans
  rw [abs_sub_comm (j + 1 / 2 : ℝ)]
  linarith only [center_range hx, D.individual hj hi, (P.tile i).inclination_nonneg, D.small]

end Aligned

end SquarePacking.Deficiency.ColumnPitch
