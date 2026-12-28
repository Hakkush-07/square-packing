module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BandRegion
import Mathlib.Tactic.Linarith

/-! # Low velocity on an arbitrary band of the selected board -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q σ S η a t u ε : ℝ} {j : Bool}
    {ν μ : Measure Point} {Y : Set Point} {b : ℝ}

def derivativeCost (L σ u ε W : ℝ) (high low : ℝ≥0∞) :=
  ENNReal.ofReal (2 / u ^ 2) * (ENNReal.ofReal (9 * σ * L ^ (3 / 5 : ℝ)) +
    ENNReal.ofReal (2 + σ) * (high + low)) + ENNReal.ofReal (ε / 2 * W)

theorem NormalTest.estimate (test : NormalTest f R σ ε u j ν μ)
    (g : UnitSquare → ℝ) (my : MeasurableSet Y) (bd : ∀ y ∈ Y, ‖y‖ ≤ b)
    (agree : ∀ y ∈ Y, ∀ i,
      (disk ((axis j).physical y) 1 ∩ (P.pinwheelCompletion i).openTile).Nonempty →
      g (P.pinwheelCompletion i) = Real.tan (signedCap δ (P.pinwheelCompletion i)))
    {high low : ℝ≥0∞}
    (hi : ν (testMargin x j Y) + μ (testMargin x j Y) ≤ high)
    (lo : (∑ i ∈ marked f R j (testMargin x j Y), lowBill f R j i) ≤ low) :
    velocityMass P.pinwheelCompletion g (axis j) Y ≤ derivativeCost L σ u ε P.waste high low := by
  apply (test g Y my bd agree).trans
  unfold derivativeCost normalCost
  rw [add_right_comm (ν _)]
  exact add_le_add (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
    (add_le_add hi lo) _)) _) le_rfl

theorem FieldPair.low_cost (pair : FieldPair f R j p q S η ν μ)
    (budget : RunBudget f R p q S σ η) (hl : 0 ≤ L) (hp : 0 < δ)
    (cap : δ ≤ slopeCutoffAngle) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (single : SingleHigh P.pinwheelCompletion δ t a)
    (nt : 0 ≤ t) (small : 3 * t ≤ q * (1 / x ^ 6))
    (away : ∀ y ∈ Y, y ∉ nearHigh P.pinwheelCompletion a x j)
    {w e ζ : ℝ} {E : ℝ≥0∞} (pw : 0 < w)
    (lo : longFloor p q x w S η e ≤ longDifference f R j p q w)
    (hi : restartFloor p q x w S η ζ ≤ restartDifference f R j p q w)
    (loss : fieldLoss x p q w S η e ζ ≤ ENNReal.ofReal w * E) :
    ν (testMargin x j Y) + μ (testMargin x j Y) ≤ E := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pw).ne'
    ENNReal.ofReal_ne_top).mp
  exact (pair.zero_cost pw lo hi Metric.isClosed_cthickening.measurableSet
    (fun z hz => budget.low_fields hl hp cap nt (single.2.1.trans single.1)
      small sep j z (low_margin single away hz))).trans loss

/-- Finite form of (11). Fix the test width before choosing the board.
For a band of half-width H the travel allowance is V times total waste,
and the only high-field term is the common variation defect E. -/
theorem low_band {ε : ℝ} (pe : 0 < ε) :
    ∃ u C V : ℝ, 0 < u ∧ 0 < C ∧ 0 < V ∧
    ∀ {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z p q σ S η a t m w e ζ H B c : ℝ}
      {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work}, RunBudget f R p q S σ η →
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → 2 * (q * (1 / x ^ 6)) < p →
      0 ≤ σ → σ ≤ u → σ ≤ 1 / 64 →
      SingleHigh P.pinwheelCompletion δ t a → 0 ≤ t → t < a → 3 * t ≤ q * (1 / x ^ 6) →
      0 < m → 2 * t ≤ m → m ≤ a → 0 < w →
      ∀ (j : Bool) (E : ℝ≥0∞),
      longFloor p q x w S η e ≤ longDifference f R j p q w →
      restartFloor p q x w S η ζ ≤ restartDifference f R j p q w →
      fieldLoss x p q w S η e ζ ≤ ENNReal.ofReal w * E →
      ∀ Y : Set Point, MeasurableSet Y → (∀ y ∈ Y, ‖y‖ ≤ B) → (∀ y ∈ Y, |y.1 - c| ≤ H) →
      velocityMass P.pinwheelCompletion (slopeWeight m) (axis j) Y ≤
        ENNReal.ofReal (C * m / (a - t)) * (diskArea (bandRadius x + 10) * ENNReal.ofReal P.waste) +
        derivativeCost L σ u ε P.waste E (bandCost x p σ H (V * P.waste)) := by
  obtain ⟨u,pu,test⟩ := normal_tests pe
  obtain ⟨C,pc,restore⟩ := restore_near_high
  obtain ⟨V,pv,travel⟩ := uniform_travel
  refine ⟨u,C,V,pu,pc,pv,?_⟩
  intro n L x s r δ M α N k K J A ρ ξ D h γ Z p q σ S η a t m w e ζ H B c P f R budget
    hl hp cap sep ns su ss single nt lt small pm tm ma pw j E lo hi loss Y my bd band
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  have tilt (i) : (P.pinwheelCompletion i).inclination ≤ δ :=
    ((single.2.2 i).elim (fun le => le.trans lt.le) Eq.le).trans single.1
  obtain ⟨ν,μ,pair,est⟩ := test budget hl hp cap sep su ss tilt j
  let U := nearHigh P.pinwheelCompletion a x j
  have mu : MeasurableSet U := nearHigh_open.measurableSet
  have big : 1 ≤ bandRadius x := by unfold bandRadius; linarith [sq_nonneg x]
  have near := restore P hl hp hs nt lt pm ma big single (axis j) (Y ∩ U)
    (my.inter mu) (fun _ h => h.2)
  have far := pair.low_cost budget hl hp cap sep single nt small
    (Y := Y \ U) (fun _ h => h.2) pw lo hi loss
  have low := budget.band_labels hl hp hs ns (travel P hl hp hs (f j).flow)
    (Y := Y \ U) (fun y h => band y h.1)
  have agree (y) (hy : y ∈ Y \ U) (i)
      (hit : (disk ((axis j).physical y) 1 ∩ (P.pinwheelCompletion i).openTile).Nonempty) :
      slopeWeight m (P.pinwheelCompletion i) = Real.tan (signedCap δ (P.pinwheelCompletion i)) := by
    obtain ⟨z,hz,mem⟩ := hit
    apply low_slope pm (ma.trans single.1) hs
    apply le_trans _ (show t ≤ m / 2 by linarith)
    exact (single.2.2 i).resolve_right fun eq => hy.2
      ⟨i,eq,z,disk_mono _ big hz,(P.pinwheelCompletion i).openTile_subset_closedTile mem⟩
  have out := est.estimate _ (my.diff mu) (fun y h => bd y h.1) agree far low
  rw [← inter_union_sdiff Y U]
  exact (lintegral_union_le ..).trans (add_le_add near out)

end SquarePacking.WastedSpace.SharpWaste.Gap
