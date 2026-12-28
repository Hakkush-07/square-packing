module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightLower
public import SquarePacking.WastedSpace.SharpWaste.Gap.LongPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A lower bound for the long field on the selected band
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w z : ℝ}

theorem flightError_measurable {v : Point → ℝ} {s : ℝ} (d : TransportDirection)
    (F : TransverseFlow v s) (w : ℝ) {G : Point → ℝ} (mg : Measurable G) :
    Measurable (flightError d F w G) :=
  (continuous_abs.measurable.comp ((mg.comp (endpoint_continuous d F w).measurable).sub
    (mg.comp (endpoint_continuous d F 0).measurable))).ennreal_ofReal

/-- The physical difference of the long field, with both endpoints
weighted by the minimum area density along the whole segment. -/
def longDifference (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q w : ℝ) :=
  let G := longField f R j p (q * (1 / x ^ 6)) (1 / x ^ 7)
  ∫⁻ z, flightError (axis j) (f j).flow w G z ∂flightMeasure (f j).flow w

/-- Keep the good sample and its pathwise lower bound. This allows
additional exclusions on the entering labels before integrating. -/
theorem RunBand.long_sample (band : RunBand f R j p q y l u B H τ)
    (prep : Prepared f R) (start : s ≤ -5)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x)
    (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (hy : y ∈ Icc 0 L)
    (pw : 0 < w) (buf : w ≤ B) (nh : 0 ≤ H) (nt : 0 ≤ τ) (st : τ ≤ w)
    (width : MeshWidths P δ p y l u w H (axis j)) :
    ∃ X : Set ℝ, MeasurableSet X ∧ ENNReal.ofReal (u - l - 20 * H) ≤ volume X ∧
      ∀ a ∈ X, ENNReal.ofReal (p - 2 * (q * (1 / x ^ 6))) *
        ENNReal.ofReal (4 * w - 2 * (τ + 4)) ≤
        ∫⁻ t, flightError (axis j) (f j).flow w (longField f R j p (q * (1 / x ^ 6))
          (1 / x ^ 7)) (t,(f j).flow.label (a,y)) := by
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨_,_,smooth⟩ := packing_flow
  have hv := (smooth _ (P.pinwheelCompletion_disjoint hl hl) hp hs (axis j)).1
  obtain ⟨T,_,V,mv,cv,get⟩ := band
  let F := (f j).flow
  let U := fun right => {z ∈ Icc l u | spanWidth P (axis j) F p y right z < 2 * w}
  have mu (a) : MeasurableSet (U a) := measurableSet_Icc.inter
    (measurableSet_lt (spanWidth_measurable P (axis j) F hv p y a) measurable_const)
  let X := Icc l u \ (V ∪ (U false ∪ U true))
  have mx : MeasurableSet X := measurableSet_Icc.diff (mv.union ((mu false).union (mu true)))
  have c : ENNReal.ofReal (u - l - 20 * H) ≤ volume X := by
    have sub : Icc l u ⊆ X ∪ (V ∪ (U false ∪ U true)) := by
      intro a ha
      exact or_iff_not_imp_right.mpr fun m => ⟨ha,m⟩
    rw [ENNReal.ofReal_sub _ (by positivity),tsub_le_iff_right,← volume_Icc]
    apply (measure_mono sub).trans
    apply (measure_union_le ..).trans
    apply add_le_add le_rfl
    apply (measure_union_le ..).trans
    apply (add_le_add cv ((measure_union_le ..).trans
      (add_le_add (width F start false) (width F start true)))).trans
    rw [← ENNReal.ofReal_add nh nh,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨X,mx,c,?_⟩
  rintro a ⟨ha,o⟩
  obtain ⟨inside,_,_,W,mw,cw,ok,two⟩ := get a ha (fun v => o (.inl v))
  have wide (right) : 2 * w ≤ spanWidth P (axis j) F p y right a := by
    apply le_of_not_gt
    intro short
    apply o
    right
    cases right
    · exact .inl ⟨ha,short⟩
    exact .inr ⟨ha,short⟩
  exact long_path hl hp hs prep (by positivity) sep (by positivity) hy pw buf nt st
    inside wide mw cw ok two

/-- The loss in sample length is at most 18H for the two-interval
description, H per short side, and one full flux for the area change.
The time loss includes both endpoints of the translation. -/
theorem RunBand.long_difference (band : RunBand f R j p q y l u B H τ)
    (prep : Prepared f R) (start : s ≤ -5)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x)
    (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (hy : y ∈ Icc 0 L)
    (pw : 0 < w) (buf : w ≤ B) (nh : 0 ≤ H) (nt : 0 ≤ τ) (st : τ ≤ w)
    (width : MeshWidths P δ p y l u w H (axis j)) {E : ℝ} (ne : 0 ≤ E)
    (loss : (∫⁻ t, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t)
      ≤ ENNReal.ofReal E) :
    ENNReal.ofReal (p - 2 * (q * (1 / x ^ 6))) * ENNReal.ofReal (4 * w - 2 * (τ + 4)) *
      ENNReal.ofReal (u - l - 20 * H - E) ≤ longDifference f R j p q w := by
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨_,_,smooth⟩ := packing_flow
  have hv := (smooth _ (P.pinwheelCompletion_disjoint hl hl) hp hs (axis j)).1
  obtain ⟨X,mx,c,each⟩ := band.long_sample prep start hl hp cap px nq sep hy pw buf nh nt st width
  let F := (f j).flow
  let G := longField f R j p (q * (1 / x ^ 6)) (1 / x ^ 7)
  have mg : Measurable G := long_measurable hl hp prep
  rw [ENNReal.ofReal_sub _ ne]
  apply (mul_le_mul_right (tsub_le_tsub c loss) _).trans
  apply flight_lower F hv (y := y) (h := w) mx
    (flightError_measurable (axis j) F w mg)
  exact each

end SquarePacking.WastedSpace.SharpWaste.Gap
