module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TracePanels
public import SquarePacking.WastedSpace.SharpWaste.Gap.Observation
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An observation region inside the return tubes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

namespace TraceGrid

variable {d shift β w Z' : ℝ} {I : Finset (ℕ × ℕ)}

/-- The quarter-width left around the outer patch absorbs both the
physical cell margin and the displacement in the difference test. -/
theorem observation_region (dir : |shift| ≤ d) (small : 196 * |β| ≤ 1)
    (nw : 0 ≤ w) (fit : w + (3 * x ^ 2 + 3) ≤ d / 4)
    (I : Finset (ℕ × ℕ)) (Y : ℕ × ℕ → ℝ) :
    ∃ V : Set Point, MeasurableSet V ∧
      (∀ i ∈ I, (patch d shift β i.2 (Y i)).outer ⊆ V) ∧
      V ⊆ (⋃ i ∈ I, Metric.closedBall (center d i.2,Y i) (49 * d)) ∧
      Metric.cthickening w (marginRegion x V) ⊆ ⋃ i ∈ I, tube d shift β i.2 (Y i) := by
  let V := ⋃ i ∈ I, (patch d shift β i.2 (Y i)).outer
  have closed : IsClosed V := isClosed_biUnion_finset fun _ _ => isClosed_Icc.prod isClosed_Icc
  have nd := (abs_nonneg _).trans dir
  refine ⟨V,closed.measurableSet,fun i hi => subset_iUnion₂_of_subset i hi Subset.rfl,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨dx,dy⟩ := tube_extent dir small (patch_sub dir hz)
    apply mem_iUnion₂.mpr
    refine ⟨i,hi,?_⟩
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨dx,dy.trans (by linarith)⟩
  intro z hz
  have near := Metric.cthickening_cthickening_subset nw
    (by positivity : 0 ≤ 3 * x ^ 2 + 3) V hz
  rw [Metric.cthickening_eq_biUnion_closedBall V (by positivity), closed.closure_eq] at near
  obtain ⟨u,hu,dist⟩ := mem_iUnion₂.mp near
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hu
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,
    abs_le,abs_le] at dist
  refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
  rw [tube_eq]
  have nr := (rise_bounds nd small).1
  obtain ⟨a,b⟩ := abs_le.mp dir
  simp only [patch,panelPatch,panel,mem_prod,mem_Icc] at mem ⊢
  constructor <;> constructor <;> linarith

/-- The number of observation boxes is charged to their total column width. -/
theorem column_bill (hx : 1 ≤ x) (nw : 0 ≤ w)
    (fit : w + (3 * x ^ 2 + 3) ≤ d / 4) (size : (I.card : ℝ) * (16 * d) ≤ Z')
    (j : Bool) (flow : (∫⁻ u, lineFlux ((axis j).sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) u) ≤ ENNReal.ofReal (x ^ 24)) :
    boxBill P δ x p σ j I (fun _ => 49 * d + (3 * x ^ 2 + 3)) ≤
      bandCost x p σ (13 * Z' + x ^ 24) 0 := by
  have px := zero_lt_one.trans_le hx
  have nd : 0 ≤ d := by linarith [sq_nonneg x]
  have nz := (show 0 ≤ (I.card : ℝ) * (16 * d) by positivity).trans size
  let u := 4 * (49 * d + (3 * x ^ 2 + 3) + (x ^ 2 + 1 / x ^ 3))
  have width : u ≤ 13 * (16 * d) := by
    unfold u
    linarith [sq_nonneg x,div_le_one_of_le₀ (one_le_pow₀ hx : 1 ≤ x ^ 3) (by positivity)]
  have bill : (∑ _i ∈ I, ENNReal.ofReal u) ≤ ENNReal.ofReal (13 * Z') := by
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [size,mul_le_mul_of_nonneg_left width (Nat.cast_nonneg (α := ℝ) I.card)]
  have fee := add_le_add bill flow
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at fee
  have sub : 13 * Z' + x ^ 24 ≤ 2 * (13 * Z' + x ^ 24 + 3 * x ^ 2 + 7 + 0) := by
    linarith [sq_nonneg x,pow_nonneg px.le 24]
  exact mul_le_mul_right (add_le_add
    (mul_le_mul_right (fee.trans (ENNReal.ofReal_le_ofReal sub)) _) le_rfl) _

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
