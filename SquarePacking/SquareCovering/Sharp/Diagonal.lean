module

public import SquarePacking.SquareCovering.Sharp.OneTile
public import SquarePacking.WastedSpace.SharpWaste.DiagonalBound
import Mathlib.Tactic.Ring

/-! # A diagonal test and an absolute variation bound on the same box -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e M α R : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem unit_rotated {ι : Type*} [Countable ι] (tile : ι → UnitSquare)
    (frame : UnitSquare) (d : TransportDirection) :
    Measurable (rotatedPhase tile frame d) := unit_measurable _

theorem profile_variation (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (frame : UnitSquare) (d : TransportDirection) (hr : 0 ≤ R)
    {s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))}
    (mem : ∀ i, i ∈ s ↔ (box frame.center (2 * R) ∩ (complete t L i).closedTile).Nonempty) :
    ∃ B, VariationBound (rotatedPhase (complete t L) frame d) R B ∧
      (∫ x in spanI R, B x) ≤
        2 * Real.pi * ((∫ p in box frame.center (2 * R + 1), density t L 12 p) +
          ∑ i ∈ s, |(complete t L i).signedAngle - frame.angle|) +
        8 * ∑ i ∈ s, |(complete t L i).signedAngle - frame.angle| := by
  let q := framedTile d frame ∘ complete t L
  obtain ⟨int, est⟩ := line_cost q s R
  refine ⟨lineCost q s R, ⟨lineCost_nonneg q s R, int, ?_⟩, est.trans ?_⟩
  · intro x hx
    exact line_variation q s hr x fun u hu =>
      framed_cover frame d mem (x, u) (by rw [centered_box]; exact ⟨hx, hu⟩)
  · have defc := defect_integral c hl frame d mem
    simp only [q, Function.comp_apply, abs_framedTile_angle]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add defc le_rfl) (by positivity)) le_rfl

private theorem phase_measurable (q : UnitSquare) : Measurable q.verticalPhase :=
  continuous_gridPhase.measurable.comp
    (measurable_snd.sub (q.continuous_coord.snd.measurable.add measurable_const))

/-- The parallel-tile comparison is done separately on each tile.
Replacing the sum by the product of the two unit characters costs at
most three times the test bound per unit of excess. -/
theorem diagonal (c : Covers t (rect L L)) (hl : 0 ≤ L) (frame : UnitSquare)
    (hr : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1)
    {s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))}
    (mem : ∀ i, i ∈ s ↔ (box frame.center (2 * R) ∩ (complete t L i).closedTile).Nonempty)
    {a b : ℝ → ℂ} (ha : DiagonalTest R e a) (hb : DiagonalTest R e b) :
    let F := rotatedPhase (complete t L) frame .horizontal
    let G := rotatedPhase (complete t L) frame .vertical
    ‖∫ p in box 0 R, diagonalResidual a b (F ∘ Prod.swap) G p‖ ≤
      diagonalCost R e * ((∑ i ∈ s, (e * |(complete t L i).signedAngle - frame.angle| +
        ((complete t L i).signedAngle - frame.angle) ^ 2)) +
        3 * ∫ p in box frame.center (2 * R + 1), density t L 12 p) := by
  intro F G
  let q := framedTile .vertical frame ∘ complete t L
  have mh : Measurable (F ∘ Prod.swap) := (unit_rotated ..).comp measurable_swap
  have mv : Measurable G := unit_rotated ..
  have nh (p) : ‖(F ∘ Prod.swap) p‖ ≤ 1 := (norm_rotatedPhase ..).le
  have nv (p) : ‖G p‖ ≤ 1 := (norm_rotatedPhase ..).le
  let f := diagonalResidual a b (F ∘ Prod.swap) G
  let X i := (q i).swapAxes.verticalPhase ∘ Prod.swap
  let Y i := (q i).verticalPhase
  let g i := diagonalResidual a b (X i) (Y i)
  have mx i : Measurable (X i) := (phase_measurable _).comp measurable_swap
  have my i : Measurable (Y i) := phase_measurable _
  have nx i p : ‖X i p‖ ≤ 1 := (norm_gridPhase _).le
  have ny i p : ‖Y i p‖ ≤ 1 := (norm_gridPhase _).le
  have hi : Integrable f := integrable_diagonalResidual ha hb mh mv nh nv
  have gi i : Integrable (g i) := integrable_diagonalResidual ha hb (mx i) (my i) (nx i) (ny i)
  have same p i (hit : p ∈ (q i).openTile) (one : ∀ j, p ∈ (q j).openTile → j = i) :
      f p = g i p := by
    have h₁ : F p.swap = X i p := single_factor (fun j => (q j).swapAxes) (i := i)
      (by simpa using hit) fun j hj => one j (by simpa using hj)
    have h₂ : G p = Y i p := single_factor q hit one
    simp only [f, g, diagonalResidual, Function.comp_apply, h₁, h₂]
  have total := integral_test (tile := q) s (framed_cover frame .vertical mem) hi gi
    (fun _ hp => diagonalResidual_outside ha hb hp)
    (fun _ _ hp => diagonalResidual_outside ha hb hp)
    (diagonalResidual_le ha hb hr he he' nh nv)
    (fun i => diagonalResidual_le ha hb hr he he' (nx i) (ny i)) same
  have tile_est i : ‖∫ p in (q i).openTile, g i p‖ ≤
      diagonalCost R e * (e * |(q i).angle| + |(q i).angle| ^ 2) := by
    rw [sq_abs]
    exact tile_diagonal_residual ha hb hr he he' (q i) (mx i) (my i) (nx i) (ny i)
      fun _ _ => ⟨rfl, rfl⟩
  have pos := diagonalCost_pos R e
  apply total.trans
  apply (add_le_add (Finset.sum_le_sum fun i _ => tile_est i)
    (mul_le_mul_of_nonneg_left (defect_integral c hl frame .vertical mem)
      (by positivity : 0 ≤ 3 * diagonalCost R e))).trans_eq
  rw [← Finset.mul_sum]
  simp only [q, Function.comp_apply, abs_framedTile_angle, sq_abs]
  ring

end SquarePacking.SquareCovering.Sharp
