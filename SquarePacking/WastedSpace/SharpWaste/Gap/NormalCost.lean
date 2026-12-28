module

public import SquarePacking.WastedSpace.SharpWaste.Gap.NormalReserve
import Mathlib.Tactic.Linarith

/-! # Directional velocity estimates on the selected packing -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q σ S η : ℝ}

/-- The high variations see the physical region, while the low bill counts
each long cell at most once. Only one normal enters this expression. -/
def normalCost (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work)
    (σ : ℝ) (j : Bool) (ν μ : Measure Point) (Y : Set Point) :=
  ENNReal.ofReal (9 * σ * L ^ (3 / 5 : ℝ)) + ENNReal.ofReal (2 + σ) *
    (ν Y + (∑ i ∈ marked f R j Y, lowBill f R j i) + μ Y)

/-- The same trim is used for the test contacts and the original
allocation. Once the measures are chosen, every test set is allowed. -/
theorem RunBudget.normal_cost (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (sep : 2 * (q * (1 / x ^ 6)) < p) :
    ∃ t > (0 : ℝ), 384 * t ≤ σ ∧ δ ≤ σ * t ∧
    ∀ j, ∃ ν μ, FieldPair f R j p q S η ν μ ∧
      ∀ (Y U : Set Point), MeasurableSet U → U ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ →
      GapCover P.pinwheelCompletion t U (testRegion (axis j) Y) →
      volume U ≤ normalCost f R σ j ν μ (testMargin x j Y) := by
  obtain ⟨hx,_,t,pt,st,dt,bound⟩ := budget.2.2.2.2.2.2.2.2
  obtain ⟨ω,law,both⟩ := budget.common_reserve hl hp cap (zero_lt_one.trans_le hx) sep
  refine ⟨t,pt,st,dt,fun j => ?_⟩
  obtain ⟨ν,μ,pair,cost⟩ := both j
  refine ⟨ν,μ,pair,fun Y U mu empty cover => ?_⟩
  have est := bound ω law _ budget.widths U mu empty _ cover
  change volume U ≤ _ + _ * ∑ i, reserve (windows f i) (R i) (ω i)
    (marginRegion x (testRegion (axis j) Y (windows f i).d)) at est
  rw [budget.normal_sum] at est
  exact est.trans (add_le_add le_rfl (mul_le_mul_right (cost _ Metric.isClosed_cthickening) _))

/-- The cutoff for the derivative test is chosen before the tolerance of
the board. The slope field is required to agree only on local tiles. -/
def NormalTest (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (σ ε u : ℝ) (j : Bool) (ν μ : Measure Point) :=
  ∀ {b : ℝ} (g : UnitSquare → ℝ) (Y : Set Point), MeasurableSet Y → (∀ y ∈ Y, ‖y‖ ≤ b) →
    (∀ y ∈ Y, ∀ i, (disk ((axis j).physical y) 1 ∩ (P.pinwheelCompletion i).openTile).Nonempty →
      g (P.pinwheelCompletion i) = Real.tan (signedCap δ (P.pinwheelCompletion i))) →
    velocityMass P.pinwheelCompletion g (axis j) Y ≤
      ENNReal.ofReal (2 / u ^ 2) * normalCost f R σ j ν μ (testMargin x j Y) +
        ENNReal.ofReal (ε / 2 * P.waste)

/-- The directional test follows directly from the near-equality budget.
It does not assume a separate assignment or a lower bound on its cost. -/
theorem normal_tests {ε : ℝ} (pe : 0 < ε) :
    ∃ u > (0 : ℝ), ∀ {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z p q σ S η : ℝ}
      {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work}, RunBudget f R p q S σ η →
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → 2 * (q * (1 / x ^ 6)) < p →
      σ ≤ u → σ ≤ 1 / 64 → (∀ i, (P.pinwheelCompletion i).inclination ≤ δ) →
      ∀ j, ∃ ν μ, FieldPair f R j p q S η ν μ ∧ NormalTest f R σ ε u j ν μ := by
  obtain ⟨u,pu,test⟩ := test_gaps pe
  refine ⟨u,pu,?_⟩
  intro n L x s r δ M α N k K J A ρ ξ D h γ Z p q σ S η P f R budget hl hp cap sep su ss tilt
  obtain ⟨t,pt,st,dt,both⟩ := budget.normal_cost hl hp cap sep
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  have small : δ ≤ t / 64 := dt.trans (by linarith [mul_le_mul_of_nonneg_right ss pt.le])
  have ds := dt.trans (mul_le_mul_of_nonneg_right su pt.le)
  intro j
  obtain ⟨ν,μ,pair,cost⟩ := both j
  refine ⟨ν,μ,pair,?_⟩
  intro b g Y my bd agree
  obtain ⟨U,mu,empty,cover,le⟩ := test P hl pt (st.trans su) hp hs ds g (axis j) Y my bd agree
    (fun i => (tilt i).trans small)
  exact le.trans (add_le_add (mul_le_mul_right (cost Y U mu empty cover) _) le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
