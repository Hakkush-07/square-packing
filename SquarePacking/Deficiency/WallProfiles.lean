module

public import SquarePacking.Deficiency.WallProfiles.Path
public import SquarePacking.Deficiency.WallShift.Scalar
public import SquarePacking.Deficiency.WallEndpoints.LabelScale
public import SquarePacking.Deficiency.PhysicalWindows.Fixed
public import SquarePacking.WastedSpace.SharpWaste.Spans.TwoApproximations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both comparisons for the long profiles in the wall estimate

Use the same retained grid, interpolation slabs and entering labels as
in W13. The extra travel cost for straight sections is paid once per axis,
independently of the number of retained strips. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallProfiles

open WastedSpace.SharpWaste

open Filter Spans Charging PhysicalWindows

/-- W17 for either restriction of the joint profiles. The constants are
independent of the grid parameters and of the packing. Only the threshold
for E uses the seed and tilt constants K and D. -/
theorem w17 :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ K D : ℝ, ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L →
    ∀ {d : TransportDirection} {l r W U Y e α J A ρ ξ h γ η : ℝ} {S : Finset ℤ}
      {Q : ↥S → Tube P.pinwheelCompletion δ} {R : ↥S → Work}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D h γ S Q →
      0 < W → γ ≤ 1 / 10 → profiles Q R l r K ρ η →
      let g := magnitude P.pinwheelCompletion δ d
      let cost := (2 * W + 2) * C * ((diskArea 200).toReal * P.waste)
      movingError W Q R g F.position ≤ ENNReal.ofReal cost ∧
      straightError W Q R g ≤ ENNReal.ofReal cost + ENNReal.ofReal (V * P.waste ^ 2) := by
  obtain ⟨C, pc, grad⟩ := directional_gradients
  obtain ⟨V, pv, travel⟩ := straightening_loss
  refine ⟨C, V, pc, pv, fun K D => ?_⟩
  filter_upwards [WallShift.real_grid K D, WallEndpoints.label_scales zero_lt_one 1 1]
    with E real scale
  intro δ β n L P hl d l r W U Y e α J A ρ ξ h γ η S Q R F grid pw sg data g cost
  obtain ⟨_, hp, cut, _⟩ := scale
  have hs : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at cut
    unfold slopeCutoffAngle at cut
    linarith [Real.pi_pos]
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cg : Continuous g := ((field_regular hd hp hs).1.comp d.physical.continuous).norm
  have basic (i) := (data i).2.2.toBasic
  have total := sum_budgets (T := Q) (S := Finset.univ) hl grid.parallel
    (fun i _ => (grid.tube i).axis) (fun i _ => basic i)
  obtain ⟨a, ma, area, away⟩ := travel P hl hp hs d
  refine label_sum (W := W) (C := (2 * W + 2) * C) pw (by positivity)
    (fun i => (basic i).budget_nn) total ma area ?_ ?_
  · intro i y hy
    have keep := grid.tube i
    have mass := keep.mass
    rw [cell_width] at mass
    have size : W ≤ 2 * (Q i).M := by nlinarith
    have inside (t : ℝ) : F.position t y ∈ closedStrip (Q i) t := by
      rw [closedStrip, keep.left, keep.right, keep.pos]
      exact ⟨(F.strictMono_position t hy.1).le, (F.strictMono_position t hy.2).le⟩
    have step := path_error (data i).2.2 hd hp hs pc.le (grad _ hd hp hs _) pw size
      keep.slope inside (fun t ht => by
        rw [keep.start, keep.stop] at ht
        rw [keep.axis]
        exact real hl grid i t ht _ (inside t))
    rw [keep.axis] at step
    exact step
  intro i y _
  exact path_compare g cg _ _ _ (F.continuous_trajectory y) y (away F y)

end SquarePacking.Deficiency.WallProfiles
