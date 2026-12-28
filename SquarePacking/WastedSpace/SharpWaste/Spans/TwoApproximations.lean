module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LongProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two L¹ approximation bounds for the retained long windows

Use the mass of each entering cell only once. The straight-line
estimate adds a single quadratic travel cost for the entire grid.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ}

def movingError (W : ℝ) {ι : Type} {tile : ι → UnitSquare} {S : Finset ℤ}
    (Q : ↥S → Tube tile δ) (R : ↥S → Work) (g : Point → ℝ) (f : ℝ → ℝ → ℝ) :=
  ∑ i : ↥S, ∫⁻ y in labels W i, pathLoss g (Q i) (R i) (fun t => f t y)

def straightError (W : ℝ) {ι : Type} {tile : ι → UnitSquare} {S : Finset ℤ}
    (Q : ↥S → Tube tile δ) (R : ↥S → Work) (g : Point → ℝ) :=
  ∑ i : ↥S, ∫⁻ y in labels W i, pathLoss g (Q i) (R i) (fun _ => y)

/-- Formula (5.2) in finite form. The threshold involves the fixed
stage constants but neither error depends on the number of windows. -/
theorem two_approximations :
    ∃ C V Y : ℝ, 0 < C ∧ 0 < V ∧ 0 < Y ∧
    ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {d : TransportDirection} {s r W M e α β K J A ρ ξ D h γ : ℝ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
      {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ} {R : ↥S → Work} {η κ : ℝ},
    LongGrid F r W M e α β K J A ρ ξ D h γ S Q → 0 < W → γ ≤ 1 / 10 →
    0 < K → 0 < D → (D + Y) * β < δ →
    (∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
    let g := magnitude P.pinwheelCompletion δ d
    let cost := (2 * W + 2) * C * ((diskArea 200).toReal * P.waste)
    movingError W Q R g F.position ≤ ENNReal.ofReal cost ∧
    straightError W Q R g ≤ ENNReal.ofReal cost + ENNReal.ofReal (V * P.waste ^ 2) := by
  obtain ⟨C,pc,grad⟩ := directional_gradients
  obtain ⟨V,pv,travel⟩ := straightening_loss
  obtain ⟨Y,py,real⟩ := real_windows
  refine ⟨C,V,Y,pc,pv,py,?_⟩
  intro n L δ P hl hp hs d s r W M e α β K J A ρ ξ D h γ F S Q R η κ
    grid pw sg pk pd thin ready g cost
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cg : Continuous g := ((field_regular hd hp hs).1.comp d.physical.continuous).norm
  have basic (i) := (grid.tube i).scaled.toBasic
  have total := sum_budgets (T := Q) (S := Finset.univ) hl grid.parallel
    (fun i _ => (grid.tube i).axis) (fun i _ => basic i)
  obtain ⟨a,ma,area,away⟩ := travel P hl hp hs d
  refine label_sum (W := W) (C := (2 * W + 2) * C) pw (by positivity)
    (fun i => (basic i).budget_nn) total ma area ?_ ?_
  · intro i y hy
    obtain ⟨B,H,data⟩ := ready i
    have keep := grid.tube i
    have lt := (mul_le_mul_of_nonneg_left (grid_budget grid i)
      (show 0 ≤ D + Y by positivity)).trans_lt thin
    have scalar := real hd hp hs (basic i) pk keep.scaled.seedTilt lt
    have mass := keep.mass
    rw [cell_width] at mass
    have size : W ≤ 2 * (Q i).M := by nlinarith
    have path := material_loss data hd hp hs pc.le (grad _ hd hp hs _) pw size
      keep.slope scalar _ (grid_member grid hy)
    rw [keep.axis] at path
    exact path
  intro i y _
  exact path_compare g cg _ _ _ (F.continuous_trajectory y) y (away F y)

end SquarePacking.WastedSpace.SharpWaste.Spans
