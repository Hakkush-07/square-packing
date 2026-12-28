module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafErrors
public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High widths and fixed transverse labels
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {μ d q ε : ℝ}
variable {p b y u B : ℝ} {T W : Set ℝ} {Q : Set Point}

theorem high_mem {d : TransportDirection} {z : Point} (pp : 0 < p)
    (bit : high P d p z = 1) :
    z ∈ rect L L ∧ ∃ i, d.physical z ∈ (P.tile i).openTile ∧ (P.tile i).inclination = p := by
  unfold high highBit raw at bit
  by_cases hit : ∃ i, d.physical z ∈ (P.tile i).openTile
  · obtain ⟨i,hi⟩ := hit
    rw [tileField_of_mem _ P.disjoint _ hi] at bit
    refine ⟨(in_board d).mp (P.contained i ((P.tile i).openTile_subset_closedTile hi)),i,hi,?_⟩
    split at bit
    · assumption
    exact (zero_ne_one bit).elim
  rw [tileField_of_outside _ _ (not_exists.mp hit),ite_eq_right pp.ne] at bit
  exact (zero_ne_one bit).elim

/-- Length measured in the original independent variable of the flow. -/
theorem width_le_cover {d : TransportDirection} {v : Point → ℝ}
    {F : TransverseFlow v s} {right : Bool} {E : Set ℝ} (me : MeasurableSet E)
    (cover : ∀ t ∈ spanInterval L y right, high P d p (move F y t u, t) = 1 → t ∈ E) :
    ENNReal.ofReal (spanWidth P d F p y right u) ≤ volume E := by
  let g := fun t => high P d p (move F y t u, t)
  have pos (t) : 0 ≤ g t := by unfold g high highBit; split <;> simp
  have m : Measurable g := (high_measurable P d p).comp
    (((F.continuous_trajectory (F.label (u,y))).prodMk continuous_id').measurable)
  have i : IntegrableOn g (spanInterval L y right) := by
    apply (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono' m.aestronglyMeasurable
    apply ae_of_all
    intro t
    unfold g high highBit
    split <;> simp
  rw [spanWidth,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ pos)]
  have eq : (∫⁻ t, E.indicator (fun _ => (1 : ℝ≥0∞)) t) = volume E := by
    rw [lintegral_indicator me,setLIntegral_const,one_mul]
  apply le_trans _ (le_trans (setLIntegral_le_lintegral (spanInterval L y right) _) eq.le)
  apply setLIntegral_mono' measurableSet_uIcc
  intro t ht
  by_cases h : g t = 1
  · rw [h,indicator_of_mem (cover t ht h),ENNReal.ofReal_one]
  have hz : g t = 0 := by
    unfold g high highBit at h ⊢
    split <;> simp_all only [ite_true,ite_false,not_true_eq_false]
  rw [hz,ENNReal.ofReal_zero]
  exact zero_le

theorem visit {v : Point → ℝ} {F : TransverseFlow v s}
    {d : TransportDirection} {τ : ℝ} (nt : 0 ≤ τ)
    (mw : MeasurableSet W) (cw : volume W ≤ ENNReal.ofReal τ)
    (right : Bool) (wide : τ < spanWidth P d F p y right u) :
    ∃ t ∈ spanInterval L y right, t ∉ W ∧ high P d p (move F y t u, t) = 1 := by
  by_contra! miss
  have h := width_le_cover (P := P) (y := y) (u := u) (F := F) (d := d) (p := p)
    (right := right) mw fun t ht h => Classical.byContradiction fun o => miss t ht o h
  exact not_le.mpr wide ((ENNReal.ofReal_le_ofReal_iff (by assumption)).mp (h.trans cw))

theorem Follows.width (ok : Follows f R j p b μ y u T W Q)
    (pp : 0 < p) (hv : ContDiff ℝ 1
      ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (fixed : FixedLabels (f j).flow (f (!j)).flow L B T)
    (mw : MeasurableSet W) (right : Bool) :
    ENNReal.ofReal (spanWidth P (axis j) (f j).flow p y right u) ≤
      volume W + ENNReal.ofReal B := by
  let a := (f j).flow.label (u,y)
  have perp (z : Point) : (axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)
      z.swap = -(axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ) z := by
    cases j <;> simp [axis,TransportDirection.sectionVelocity]
  have c : Continuous (crossingLabel (f j).flow (f (!j)).flow a) :=
    continuous_iff_continuousAt.mpr fun t => (crossing_derivative _ _ hv perp a t).continuousAt
  have m := (measurableSet_Icc (a := (0 : ℝ)) (b := L)).inter
    ((((f j).flow.continuous_trajectory a).measurable (measurableSet_Icc (a := (0 : ℝ))
      (b := L))).inter (c.measurable fixed.1))
  apply le_trans _ (add_le_add le_rfl (fixed.2.2 a))
  apply le_trans _ (measure_union_le ..)
  apply width_le_cover (mw.union m)
  intro t _ bit
  by_cases out : t ∈ W
  · exact .inl out
  have mem := (high_mem pp bit).1
  exact .inr ⟨mem.2,mem.1,(ok t mem.2 out mem).1.2 bit⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
