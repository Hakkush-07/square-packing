module

public import SquarePacking.SquareCovering.Sharp.ColumnCap
public import SquarePacking.SquareCovering.Sharp.Projection
public import SquarePacking.WastedSpace.SharpWaste.Spans.LineTravel
public import SquarePacking.WastedSpace.SharpWaste.Spans.LineEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A signed column with controlled variation and real angular field -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r W a T η A ε σ μ B D X : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {I : Finset ℤ} {Q : ↥I → WindowProfile}

def column (t : Fin n → UnitSquare) (L δ a y : ℝ) := signedTilt t L δ (a, y)

theorem column_step (hp : 0 < δ) {C : ℝ}
    (grad : ∀ p, ‖fderiv ℝ (component t L δ .horizontal) p‖ ≤ C * density t L 200
      (TransportDirection.horizontal.physical p)) (a x y : ℝ) :
    |column t L δ a x - column t L δ a y| ≤
      ∫ u in uIcc x y, C * density t L 200 (a, u) := by
  let f := component t L δ .horizontal
  have cf := smooth_component t L hp .horizontal
  have jump : |f (x, a) - f (y, a)| ≤ ∫ u in uIcc x y, |transverseDerivative f (u, a)| := by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h, abs_sub_comm]
      exact section_variation cf a (right_mem_Icc.mpr h)
    rw [uIcc_of_ge h]
    exact section_variation cf a (right_mem_Icc.mpr h)
  have ci : Continuous (fun u => |transverseDerivative f (u, a)|) :=
    ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
  have cj : Continuous (fun u => C * density t L 200 (a, u)) :=
    continuous_const.mul ((continuous_density ..).comp (continuous_const.prodMk continuous_id'))
  apply jump.trans
  apply integral_mono ci.integrableOn_Icc cj.integrableOn_Icc
  intro u
  have h := (fderiv ℝ f (u, a)).le_opNorm (1, 0)
  rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
  exact h.trans (grad _)

theorem column_real (c : Covers t (rect L L)) (hl : 0 ≤ L) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (low : ∀ y, envelope t (a, y) ≤ δ) (y : ℝ) :
    ‖vector t L δ (a, y)‖ = |column t L δ a y| := by
  have im : average t L (crossCap δ) (a, y) = 0 := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply average_close (cross_bound hp hs)
    intro z hz
    obtain ⟨i, hit, eq⟩ := owner_hit c hl z
    have near := near_box (disk_subset_box _ _ hz)
    have h := envelope_dominates hit (show dist z (a, y) ≤ 60 by linarith)
    rw [eq] at h
    have small : (representative t L z).inclination ≤ Real.pi / 8 := h.trans ((low y).trans hs)
    rw [raw, crossCap, ite_eq_left small, sub_zero, abs_zero]
  simp only [column, signedTilt, vector, im]
  exact Complex.norm_real _

theorem column_rate :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ T : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ Real.pi / 8 →
      0 < T → T ≤ δ →
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (C * (n - L ^ 2 : ℝ) / T) ∧
        ∀ a ∉ X, (∀ y, envelope t (a, y) ≤ T) ∧
          (∀ y, ‖vector t L δ (a, y)‖ = |column t L δ a y|) ∧
          ∃ w, RegularLine (column t L δ a) w T L := by
  obtain ⟨C, pc, grad⟩ := component_gradient
  obtain ⟨B, pb, pro⟩ := projection
  refine ⟨C * (diskArea 200).toReal + B, by positivity, ?_⟩
  intro n t L δ T c hl opt hp hs pt ht
  obtain ⟨_, X, _, ix, _, nx, _, size, _, dom⟩ := pro c hl opt
  obtain ⟨iw, mass⟩ := density_integral c hl 200
  let E := (n : ℝ) - L ^ 2
  have ne : 0 ≤ E := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have cw : Continuous (fun z => C * density t L 200 z) :=
    continuous_const.mul (continuous_density ..)
  have nw (z) : 0 ≤ C * density t L 200 z := mul_nonneg pc.le ENNReal.toReal_nonneg
  have price : (∫ z, C * density t L 200 z) ≤ C * (diskArea 200).toReal * E / T * T := by
    rw [integral_const_mul, mass, div_mul_cancel₀ _ pt.ne', mul_assoc]
  obtain ⟨Y, _, cost, good⟩ := line_cuts cw nw (iw.const_mul C) pt price .vertical
  refine ⟨Y ∪ {a | T ≤ X a}, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add cost ((tail_volume ix nx pt).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right size pt.le)))).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (mul_nonneg pb.le ne) pt.le),
      add_mul, add_div]
  intro a out
  obtain ⟨hy, hx⟩ := not_or.mp out
  have low (y : ℝ) : envelope t (a, y) ≤ δ := (dom _).1.trans ((le_of_not_ge hx).trans ht)
  obtain ⟨ig, bd, _⟩ := good a hy
  have cont : Continuous (fun y : ℝ => (a, y)) := continuous_const.prodMk continuous_id'
  refine ⟨fun y => (dom (a, y)).1.trans (le_of_not_ge hx),
    column_real c hl hp hs low, _, (smooth_component t L hp .vertical).continuous.comp cont,
    cw.comp cont, ig, fun _ => nw _, bd, ?_, column_step hp (grad c hl hp hs .horizontal) a⟩
  intro y far
  suffices vector t L δ (a, y) = 0 from congrArg Complex.re this
  apply (fields_zero t hp hs ?_).1
  intro z hz h
  have k := abs_lt.mp (disk_coord hz).2
  change _ < z.2 - y ∧ z.2 - y < _ at k
  rcases far with left | right <;> linarith [h.2.1, h.2.2]

end SquarePacking.SquareCovering.Sharp
