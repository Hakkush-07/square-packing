module

public import SquarePacking.Deficiency.PhysicalWindows.LongGrid
public import SquarePacking.WastedSpace.SharpWaste.Spans.ScalarWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real branch on the retained physical grid

The seed bound and the measured cost of a retained cell are sufficient.
No sign assumptions on the auxiliary constants of W13 are needed. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

open Filter Spans Charging PhysicalWindows

theorem real_grid (K D : ℝ) :
    ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L →
    ∀ {d : TransportDirection} {l r W U Y e α J A ρ ξ b γ : ℝ} {I : Finset ℤ}
      {V : ↥I → Tube P.pinwheelCompletion δ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D b γ I V →
      ∀ i : ↥I, ∀ t ∈ Icc l r, ∀ x ∈ closedStrip (V i) t,
        magnitude P.pinwheelCompletion δ d (x, t) =
          |sectionAngle P.pinwheelCompletion δ d (x, t)| := by
  obtain ⟨C, pc, real⟩ := real_windows
  let R := |D| + |K| + 1
  have pr : 0 < R := by unfold R; positivity
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).const_mul (R + C)
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 8))] with E pe size small
  intro δ β n L P hl d l r W U Y e α J A ρ ξ b γ I V F G i t ht x hx
  have pd : 0 < δ := Real.rpow_pos_of_pos pe _
  have cut : δ ≤ Real.pi / 8 := by simpa only [δ, neg_div] using small
  have ratio : (R + C) * β < δ := by
    have eq : β / δ = E ^ (-(1 / 24 : ℝ)) := by
      unfold β δ
      rw [← Real.rpow_sub pe]
      norm_num
    rw [← eq, ← mul_div_assoc, div_lt_iff₀ pd, one_mul] at size
    exact size
  have B := G.tube i
  have bound : (V i).budget ≤ β := by
    have ret := (G.retained i).2.1
    unfold Tube.budget Restart.swept
    rw [B.left, B.right, B.start, B.stop]
    simp only [Function.comp_apply, B.pos, B.axis]
    exact ret
  have tilt : (V i).tilt 1 ≤ R * (V i).budget := by
    have low := B.scaled.seedTilt
    have le : 1 - K ≤ R - D := by
      unfold R
      linarith [le_abs_self D, neg_le_abs K]
    unfold Tube.tilt at low ⊢
    linarith only [low, mul_le_mul_of_nonneg_right le B.scaled.nn]
  have thin := (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ R + C)).trans_lt ratio
  have mem : t ∈ Icc (V i).l (V i).r := by rwa [B.start, B.stop]
  have eq := real (P.pinwheelCompletion_disjoint hl hl) pd cut B.scaled.toBasic zero_lt_one
    tilt thin t mem x hx
  rwa [B.axis] at eq

end SquarePacking.Deficiency.WallShift
