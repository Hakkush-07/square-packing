module

public import SquarePacking.Deficiency.LocalEstimates.PrimitiveCost
public import SquarePacking.WastedSpace.SharpWaste.Spans.RemotePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The straight primitive at every physical section

The two endpoints use the same flow and the same error bound. The
factor at the far wall is the grid phase of the side length, hence one
on an integer board. The initial phase cancels from the comparison.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

/-- For μ = E^(-1/2) the section error is O(E^(3/2)). The endpoints -5 and
L + 5 lie outside the support of the field. The integrals in the phases
run from the observation time t toward the respective endpoints. -/
theorem straight_primitive :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ μ E : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → P.waste ≤ E → 1 ≤ E →
      0 < μ → μ ≤ δ / 2 → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let g := magnitude tile δ d
      ∀ t ∈ Icc 0 L, ∃ Z : ℝ → ℝ≥0∞, Measurable Z ∧
        (∫⁻ x, Z x) ≤ ENNReal.ofReal (C * (E / μ + μ * E ^ 2)) ∧
        ∀ x ∈ Icc 0 L, let H := phaseSection tile d t x
          ENNReal.ofReal ‖H - gridPhase (primitive g x t (-5))‖ ≤ Z x ∧
          ENNReal.ofReal ‖H - gridPhase L * gridPhase (primitive g x t (L + 5))‖ ≤ Z x := by
  obtain ⟨N, pn, lines⟩ := line_restriction
  obtain ⟨K, pk, travel⟩ := uniform_travel
  obtain ⟨A, pa, labels⟩ := label_budget
  obtain ⟨B, pb, drift⟩ := signed_drift
  obtain ⟨C, pc, energy⟩ := field_energy
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨2 * (N + 4 * K) + 4 * A + 2 * Real.pi * (4 * B + C), by positivity, ?_⟩
  intro n L δ μ E P hl he large pm cut hs d tile g t ht
  have pe := zero_lt_one.trans_le large
  have nw := P.waste_nonneg hl hl
  have hp : 0 < δ := by linarith
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have sm : μ ≤ 1 := by linarith [Real.pi_le_four]
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨U, mu, cu, safe⟩ := lines P hl pm (by linarith : μ < δ) cap d
  obtain ⟨V, mv, cv, good⟩ := end_margins (L := L) pn pk pe pm sm mu (cu.trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he pn.le) pm.le)))
  obtain ⟨b, mb, cb, compare⟩ := drift P hl hp cap d
  obtain ⟨mc, cc⟩ := energy P hl hp cap he large d
  let c := fun x => ∫⁻ u, ENNReal.ofReal (g (x, u) ^ 2)
  obtain ⟨smooth, _, flows⟩ := flow _ hd hp cap d
  obtain ⟨F⟩ := flows (-5)
  obtain ⟨D, budget, cost⟩ := labels P hl hp hs d F (by norm_num) (show 0 ≤ L + 5 by linarith)
  have time : t ∈ Icc (-5) (L + 5) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let a := fun x => ENNReal.ofReal (min 2 (2 * D (F.label (x, t)) / μ))
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr fun p =>
    (F.hasFDerivAt_label smooth p).continuousAt
  have ma : Measurable a := (measurable_const.min ((measurable_const.mul
    (budget.measurable.comp (cl.measurable.comp
      (measurable_id'.prodMk measurable_const)))).div_const μ)).ennreal_ofReal
  have ca : (∫⁻ x, a x) ≤ ENNReal.ofReal (4 * A * E / μ) := by
    apply (residual_cost F smooth budget.integrable budget.nonneg
      (fun y => budget.jac y t time) pm sm).trans
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (cost.trans (mul_le_mul_of_nonneg_left he pa.le))
      (by positivity : 0 ≤ 4 / μ)).trans_eq (by ring)
  have cb' := cb.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nw he 2) pb.le))
  obtain ⟨mz, price⟩ := total_error_bound (c := c) pm sm pe (by positivity : 0 < N + 4 * K)
    (by positivity : 0 < 4 * A) pb pc mv ma mb mc cv ca cb' cc
  refine ⟨totalError μ V a b c, mz, price, ?_⟩
  intro x hx H
  by_cases bad : x ∈ V
  · have two : ENNReal.ofReal 2 ≤ totalError μ V a b c x := by
      rw [totalError, indicator_of_mem bad]
      exact le_self_add
    have h := circle_cost (norm_phaseSection tile d t x) (show ‖(1 : ℂ)‖ = 1 by simp)
      (primitive g x t (-5))
    rw [one_mul] at h
    exact ⟨h.trans two, (circle_cost (norm_phaseSection ..) (norm_gridPhase L) _).trans two⟩
  obtain ⟨outside, margins⟩ := good x hx bad
  let y := F.label (x, t)
  have atX : F.position t y = x := F.position_label (x, t)
  have near (u : ℝ) : F.position u y ∈ Icc 0 L := by
    apply margins
    have lim (z) := (travel P hl hp cap F z y).trans (mul_le_mul_of_nonneg_left he pk.le)
    apply (abs_sub_le _ y _).trans
    rw [abs_sub_comm y, two_mul]
    exact add_le_add (lim u) (atX ▸ lim t)
  have along := compare F t y
  dsimp only at along
  rw [atX] at along
  have result (u) (hu : u ∈ Icc (-5) (L + 5)) :
      ENNReal.ofReal ‖H - phaseSection tile d u (F.position u y) *
        gridPhase (primitive g x t u)‖ ≤ totalError μ V a b c x := by
    apply le_add_left
    exact section_comparison hd hp hs pm cut F budget time x hu (fun z =>
      ⟨((safe x outside).2 z).1, ((safe x outside).2 z).2.1⟩) along
  have left := result (-5) (left_mem_Icc.mpr (time.1.trans time.2))
  have right := result (L + 5) (right_mem_Icc.mpr (time.1.trans time.2))
  unfold tile at left right
  rw [left_phase P hl d (near _), one_mul] at left
  rw [right_phase P hl d (near _)] at right
  exact ⟨left, right⟩

end SquarePacking.Deficiency.LocalEstimates
