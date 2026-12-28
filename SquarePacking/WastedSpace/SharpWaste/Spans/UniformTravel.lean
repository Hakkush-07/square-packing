module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Stationary
public import SquarePacking.WastedSpace.SharpWaste.Spans.CapLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform travel and the cost of returning to a straight column

Compare any label with a stationary exterior label. The velocity
variation in the intervening tube is bounded by the full waste
integral. This avoids excluding any further labels.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

theorem uniform_travel :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ {d : TransportDirection} {s : ℝ}
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    ∀ t y, |F.position t y - y| ≤ C * P.waste := by
  obtain ⟨J,pj,flow⟩ := packing_flow
  refine ⟨J * (1 + (diskArea 200).toReal),by positivity,?_⟩
  intro n L δ P hl hp hs d s F t y
  obtain ⟨cv,grad,_⟩ := flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d
  let x := min (-1) y
  have xy : x ≤ y := min_le_right ..
  have start := fixed_wall hl hp hs F (x := x) (.inl (min_le_left ..)) t
  have move := position_variation F cv t (x := x) (y := y) (z := y) ⟨xy,le_rfl⟩
  rw [start,sub_self,sub_zero] at move
  let w := windowDensity P.pinwheelCompletion ∘ d.physical
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  have it : Integrable w volume := (physical_volume d).integrable_comp_of_integrable iw
  have nw (z) : 0 ≤ w z := ENNReal.toReal_nonneg
  have lr : min s t ≤ max s t := min_le_max
  have cost := cost_from_density F xy lr cv cw (C := J) (fun p _ =>
    (grad p).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity ..) pj.le))
  have total := Restart.swept_total F cw it nw xy lr
  have eq : (∫ z, w z) = (diskArea 200).toReal * P.waste :=
    (integral_physical d _).trans mass
  rw [eq] at total
  exact (move.trans cost).trans ((mul_le_mul_of_nonneg_left total pj.le).trans
    (by linarith only [mul_nonneg pj.le (P.waste_nonneg hl hl)]))

theorem straightening_loss :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
    let g := magnitude P.pinwheelCompletion δ d
    ∃ a : ℝ → ℝ≥0∞, Measurable a ∧
      (∫⁻ y, a y) ≤ ENNReal.ofReal (C * P.waste ^ 2) ∧
      ∀ {s : ℝ} (F : TransverseFlow (d.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) s), ∀ y,
      (∫⁻ t, ENNReal.ofReal |g (F.position t y,t) - g (y,t)|) ≤ a y := by
  obtain ⟨B,pb,move⟩ := uniform_travel
  obtain ⟨A,pa,lines⟩ := packing_lines
  refine ⟨2 * B * A,by positivity,?_⟩
  intro n L δ P hl hp hs d g
  obtain ⟨w,mw,bound,along,_⟩ := lines P hl hp hs d
  let D := B * P.waste
  have nd : 0 ≤ D := mul_nonneg pb.le (P.waste_nonneg hl hl)
  have m := line_measurable mw D
  refine ⟨fun y => ∫⁻ t, lineError w D y t,m.lintegral_prod_right,?_,?_⟩
  · rw [lintegral_lintegral_swap (f := lineError w D) m.aemeasurable]
    have eq := line_total mw nd 0
    simp only [add_zero] at eq
    rw [eq]
    apply (mul_le_mul_right bound _).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold D
    ring
  intro s F y
  exact lintegral_mono fun t => (along y _ t).trans (in_line (move P hl hp hs F t y))

end SquarePacking.WastedSpace.SharpWaste.Spans
