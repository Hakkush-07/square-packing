module

public import SquarePacking.WastedSpace.SharpWaste.Charging.JointVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the two contact trims before the packing scale

For a prescribed loss τ, first fix the split threshold ρ.
Then choose the transverse margin η. The remaining smallness
conditions belong to the windows and their endpoint errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Accuracy (τ ρ η κ : ℝ) : Prop where
  pos : 0 < τ
  small : τ ≤ 1
  split : 0 < ρ
  narrow : 32 * ρ ≤ τ
  trim : 0 < η
  fine : 384 * η ≤ τ * ρ
  relative : 0 ≤ κ
  loss : 4 * κ ≤ τ

variable {τ ρ η κ : ℝ}

theorem Accuracy.bounds (A : Accuracy τ ρ η κ) :
    8 * η ≤ ρ ∧ κ ≤ 2 ∧ 0 ≤ 1 - ρ - 4 * η ∧
      1 / 2 ≤ (1 - ρ - 4 * η) ^ 2 ∧ 1 - (1 - ρ - 4 * η) ^ 2 ≤ τ / 8 ∧
      factor η ρ κ ≤ 2 + τ / 2 := by
  have pr := A.split
  have pe := A.trim
  have le := A.small
  have split := A.narrow
  have nk := A.relative
  have loss := A.loss
  have fine : 384 * η ≤ ρ := A.fine.trans (mul_le_of_le_one_left pr.le le)
  have fit : 3 / 4 ≤ 1 - ρ - 4 * η := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (1 - ρ - 4 * η - 3 / 4)]
  · linarith only [fine, split, pe, sq_nonneg (ρ + 4 * η)]
  have trim : 24 * η / ρ ≤ τ / 16 := by
    rw [div_le_iff₀ pr]
    linarith only [A.fine]
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left trim (by positivity : (0 : ℝ) ≤ 2 + κ),
    mul_le_of_le_one_right nk le, loss, A.pos]

theorem finite_charge {α β γ : Type*} {n : ℕ} {L : ℝ}
    (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (W : Windows γ) (F G : Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ F.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (S : Finset β) (D : β → Piece α η ρ κ) (fit : Matched S D F)
    (A : Accuracy τ ρ η κ) (δ : ℝ)
    (long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k) :
    (∑ i ∈ S, (D i).variation) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * P.waste) := by
  obtain ⟨trim, sk, pu, half, loss, factor_le⟩ := A.bounds
  have v := joint_variation P hl W F G slabs smooth S D fit A.trim.le A.split trim
    A.relative sk δ pu long
  let u := 1 - ρ - 4 * η
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nt := A.pos
  have nw := P.waste_nonneg hl hl
  have bound : G.jumps δ ≤ 4 * P.waste := by
    have h := joint_charge P hl W F G slabs smooth δ pu long
    linarith only [F.nonneg (P.pinwheelCompletion_disjoint hl hl),
      mul_le_mul_of_nonneg_right half nj, h]
  have slack : (1 - u ^ 2) * G.jumps δ ≤ τ / 2 * P.waste :=
    (mul_le_mul_of_nonneg_right loss nj).trans
      ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ τ / 8)).trans_eq (by ring))
  have ineq : G.jumps δ ≤ u ^ 2 * G.jumps δ + τ / 2 * P.waste := by linarith only [slack]
  have le := ENNReal.ofReal_le_ofReal ineq
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at le
  apply (add_le_add le_rfl le).trans
  rw [← add_assoc]
  apply (add_le_add v le_rfl).trans
  have nf : 0 ≤ factor η ρ κ := by
    have := A.trim
    have := A.split
    have := A.relative
    unfold factor
    positivity
  rw [← ENNReal.ofReal_add (mul_nonneg nf nw) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right factor_le nw])

end SquarePacking.WastedSpace.SharpWaste.Charging
