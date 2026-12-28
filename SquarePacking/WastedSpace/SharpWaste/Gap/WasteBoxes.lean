module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CommonReserve
public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The waste of a union of observation regions
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool}
    {p q σ S η : ℝ}

theorem RunBudget.widths (budget : RunBudget f R p q S σ η) :
    ∀ i, ∀ u ∈ Icc (R i).first (R i).last, (windows f i).width u ≤ 3 * x ^ 2 := by
  obtain ⟨_,_,_,⟨⟨_,_,ready⟩,_⟩,_,_,_,_,hx,sg,_⟩ := budget
  intro i u hu
  obtain ⟨_,_,data⟩ := ready i
  have live := extends_time data hu
  rcases i with ⟨j,i|i⟩
  · have info := (f j).retained.tube i
    change u ∈ Icc ((f j).large i).l ((f j).large i).r at live
    rw [info.start,info.stop] at live
    have width := ((f j).retained.retained i).2.2.1 u live
    rw [cell_width] at width
    have one : 1 / x ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hx) (by positivity)
    change ((f j).large i).width u ≤ _
    rw [Tube.width,info.left,info.right,info.pos]
    linarith only [(abs_le.mp width).2,one,one_le_pow₀ (n := 2) hx]
  exact (short_width (f j) sg i u live).1

/-- Physical margin for an omitted smooth interval or a split slab. -/
def marginRegion (x : ℝ) (U : Set Point) := Metric.cthickening (3 * x ^ 2 + 3) U

variable {ι : Type}

/-- Projected low variation. The radii include the physical margin, and
the additional cell width is paid here. -/
def boxBill (P : Packing (Fin n) L L) (δ x p σ : ℝ) (j : Bool) (I : Finset ι) (d : ι → ℝ) :=
  let a := 2 * (p * x ^ 6) ^ 2
  let W := ∑ k ∈ I, ENNReal.ofReal (4 * (d k + (x ^ 2 + 1 / x ^ 3)))
  let E := ∫⁻ u, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) u
  ENNReal.ofReal (2 / x ^ 12) *
    (ENNReal.ofReal a * (W + E) + ENNReal.ofReal (σ / 5 * a * x ^ 30))

/-- All original payments are accounted for by the four physical measures
and the entering labels of the affected cells. No selection depends on U. -/
theorem RunBudget.waste_boxes (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (ns : 0 ≤ σ) (sep : 2 * (q * (1 / x ^ 6)) < p) :
    ∃ ν₁ ν₂ : Bool → Measure Point, (∀ j, FieldPair f R j p q S η (ν₁ j) (ν₂ j)) ∧
      ∀ U : Set Point, MeasurableSet U → U ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ →
      ∀ {ι : Type} (I : Finset ι) (a t d : Bool → ι → ℝ),
        (∀ j, BoxCover j (marginRegion x U) I (a j) (t j) (d j)) →
        volume U ≤ ENNReal.ofReal (9 * σ * L ^ (3 / 5 : ℝ)) +
          ENNReal.ofReal (2 + σ) * ∑ j,
            (ν₁ j (marginRegion x U) + boxBill P δ x p σ j I (d j) + ν₂ j (marginRegion x U)) := by
  obtain ⟨hx,_,_,_,_,_,bound⟩ := budget.2.2.2.2.2.2.2.2
  have px := zero_lt_one.trans_le hx
  obtain ⟨ω,law,both⟩ := budget.common_reserve hl hp cap px sep
  choose ν₁ ν₂ pair all using both
  refine ⟨ν₁,ν₂,pair,?_⟩
  intro U mu empty ι I a t d cover
  apply (bound ω law _ budget.widths U mu empty (fun _ => U) (fun _ _ _ _ _ _ h => h)).trans
  apply add_le_add le_rfl
  apply mul_le_mul_right
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro j _
  apply (all j (marginRegion x U) Metric.isClosed_cthickening).trans
  exact add_le_add (add_le_add le_rfl (budget.low_boxes hl hp cap px ns I (a j) (t j) (d j)
    _ (budget.marked_box (cover j)))) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
