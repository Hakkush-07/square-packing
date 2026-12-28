module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StripLong
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripCover
public import SquarePacking.WastedSpace.SharpWaste.Gap.WholeBand
import Mathlib.Tactic.Linarith

/-! # The full slope on a finite union of moving strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w S σ η ε d : ℝ}
    {ν μ : Measure Point}

def stripLow (p x σ : ℝ) (c : ℝ≥0∞) :=
  let A := 2 * (p * x ^ 6) ^ 2
  ENNReal.ofReal (2 / x ^ 12) *
    (ENNReal.ofReal A * c + ENNReal.ofReal (σ / 5 * A * x ^ 30))

/-- Use the same label set to pay for the low cells and to exclude
long paths from the lower test. The restarted cost is the actual
measure of the buffered region, with no change of the selected board. -/
theorem NormalTest.strip_velocity (test : NormalTest f R σ ε d j ν μ)
    (pair : FieldPair f R j p q S η ν μ)
    (budget : RunBudget f R p q S σ η) (band : RunBand f R j p q y l u B H τ)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (tilt : ∀ i, (P.pinwheelCompletion i).inclination ≤ δ / 2)
    (ns : 0 ≤ σ) (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (hy : y ∈ Icc 0 L)
    (pw : 0 < w) (buf : w ≤ B) (nh : 0 ≤ H) (nt : 0 ≤ τ) (st : τ ≤ w)
    (width : MeshWidths P δ p y l u w H (axis j))
    {Y : Set Point} {bnd : ℝ} (my : MeasurableSet Y) (bd : ∀ z ∈ Y, ‖z‖ ≤ bnd)
    {ι : Type} {I : Finset ι} {a b : ι → ℝ} {m : ℝ} (sub : Y ⊆ strips (f j).flow I a b m) :
    let v := (axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)
    let c := stripCost (v := v) I a b (m + 2 * (3 * x ^ 2 + 7))
    let long := stripLoss p q x S η w τ l u H c (∫⁻ t, lineFlux v t) / ENNReal.ofReal w
    velocityMass P.pinwheelCompletion (slopeWeight δ) (axis j) Y ≤
      derivativeCost L σ d ε P.waste (long + μ (testMargin x j Y)) (stripLow p x σ c) := by
  intro v c long
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨_,_,smooth⟩ := packing_flow
  have hv := (smooth _ hd hp hs (axis j)).1
  have speed (z : Point) : |v z| ≤ 1 := (flow_speed hd hp hs _ z).trans
    (by unfold slopeCutoffAngle at cap; linarith [pi_le_four])
  obtain ⟨W,mw,cw,cover⟩ := buffered_strips (x := x) (j := j) (f j).flow hv speed
    (le_max_right bnd 0) (fun z hz => (bd z hz).trans (le_max_left ..)) sub
  apply test.estimate _ my bd (fun _ _ i _ => full_slope hp hs (tilt i))
  · apply add_le_add _ le_rfl
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr pw).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact pair.long_strip budget band hl hp cap nq sep hy pw buf nh nt st width
      Metric.isClosed_cthickening.measurableSet mw cw cover
  have px := zero_lt_one.trans_le budget.2.2.2.2.2.2.2.2.1
  have labels := budget.low_labels hl hp hs px ns (marked f R j (testMargin x j Y))
    (X := W) (fun _ hit _ hy => by
      obtain ⟨t,ht⟩ := marked_visit hit hy
      exact cover t _ ht)
  exact labels.trans (mul_le_mul_right (add_le_add (mul_le_mul_right cw _) le_rfl) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
