module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OffLabels
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalFields
import Mathlib.Tactic.Linarith

/-! # The long variation left inside a union of strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w S σ η : ℝ}
    {ν μ : Measure Point}

def stripLoss (p q x S η w τ l u H : ℝ) (width flux : ℝ≥0∞) :=
  let gap := p - 2 * (q * (1 / x ^ 6))
  let total := ENNReal.ofReal (1 + 1 / x ^ 5) *
    ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * gap)
  ENNReal.ofReal w * total - ENNReal.ofReal gap * ENNReal.ofReal (4 * w - 2 * (τ + 4)) *
    (ENNReal.ofReal (u - l - 20 * H) - (width + 2 * flux))

/-- Sample only paths that miss the target. These force a definite
amount of the long variation onto its complement, including when
the boundary carries mass. -/
theorem FieldPair.long_strip (pair : FieldPair f R j p q S η ν μ)
    (budget : RunBudget f R p q S σ η) (band : RunBand f R j p q y l u B H τ)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (hy : y ∈ Icc 0 L)
    (pw : 0 < w) (buf : w ≤ B) (nh : 0 ≤ H) (nt : 0 ≤ τ) (st : τ ≤ w)
    (width : MeshWidths P δ p y l u w H (axis j))
    {Y : Set Point} (my : MeasurableSet Y) {W : Set ℝ} (mw : MeasurableSet W)
    {c : ℝ≥0∞} (cost : volume W ≤ c)
    (cover : ∀ t a, (axis j).physical ((f j).flow.position t a, t) ∈ Y → a ∈ W) :
    ENNReal.ofReal w * ν Y ≤ stripLoss p q x S η w τ l u H c
      (∫⁻ t, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) := by
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have px := zero_lt_one.trans_le budget.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,smooth⟩ := packing_flow
  have hv := (smooth _ (P.pinwheelCompletion_disjoint hl hl) hp hs (axis j)).1
  obtain ⟨X,mx,cx,each⟩ := band.long_sample budget.2.2.2.1 budget.1 hl hp cap px nq sep hy
    pw buf nh nt st width
  let F := (f j).flow
  let G := longField f R j p (q * (1 / x ^ 6)) (1 / x ^ 7)
  have mg := flightError_measurable (axis j) F w
    (show Measurable G from pair.2.2.1.1)
  have lo := flight_lower_off F hv (y := y) (h := w) mx mw mg each
  have away := (pair.2.2.1.2.2 w).1.1.2 Y (Prod.snd ⁻¹' W) my (fun z t _ hit => cover t z.2 hit)
  rw [abs_of_pos pw] at away
  have used := (mul_le_mul_right (tsub_le_tsub cx (add_le_add cost le_rfl)) _).trans
    (lo.trans away)
  have le := add_le_add (le_refl (ENNReal.ofReal w * ν Y)) used
  rw [← mul_add,measure_add_measure_compl my] at le
  have sum := le.trans (mul_le_mul_right pair.1 _)
  have fin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := w))
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 + 1 / x ^ 5))
      (ENNReal.ofReal_ne_top (r := (4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * (q * (1 / x ^ 6))))))
  apply ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (le_trans le_add_self sum))
  exact sum.trans (le_tsub_add ..)

end SquarePacking.WastedSpace.SharpWaste.Gap
