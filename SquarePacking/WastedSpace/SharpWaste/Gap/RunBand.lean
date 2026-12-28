module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two intervals on the leaves of a principal band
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
    {R : Index f → Work}

/-- What is known on one retained section of a principal band. -/
def ObservedRun (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q y B H τ : ℝ) (T : Set ℝ) (z : ℝ) :=
  let b := q * (1 / x ^ 6)
  let μ := 1 / x ^ 7
  (∀ t ∈ Icc 0 L, move (f j).flow y t z ∈ Icc 0 L) ∧
  (∀ right, spanWidth P (axis j) (f j).flow p y right z ∈ Ioc τ (τ + H)) ∧
  highCharge f R j μ ((f j).flow.label (z,y)) ∈
    Ico (ENNReal.ofReal (4 * (p - 2 * b))) (ENNReal.ofReal (6 * (p - 2 * b))) ∧
  ∃ W : Set ℝ, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal τ ∧
    Follows f R j p b μ y z T W (cutStrip P (axis j) p y B) ∧
    TwoIntervals L y B W (fun t => high P (axis j) p (move (f j).flow y t z, t))

/-- At every remaining height, the exception in time is common to both
spans and both fields. The fixed transverse set is common to all heights. -/
def RunBand (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q y l u B H τ : ℝ) :=
  ∃ T : Set ℝ, FixedLabels (f j).flow (f (!j)).flow L H T ∧
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (18 * H) ∧
    ∀ z ∈ Icc l u, z ∉ V → ObservedRun f R j p q y B H τ T z

/-- The exceptional heights are measured on the sample. The lower
cost and the surplus test are measured on the entering line. -/
theorem select_runs {j : Bool} {p q y l u B H τ S : ℝ} {U T : Set ℝ} {cost : ℝ → ℝ}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) (px : 0 < x)
    (ps : 0 < S) (ph : 0 < H) (pt : 0 < τ) (pq : 0 < q)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (st : τ < 2 * B)
    (room : Icc (y - B) (y + B) ⊆ Icc 0 L) (length : S * x ^ 24 ≤ u - l + H)
    (start : s ≤ -5) (stop : L + 5 ≤ r) (adj : ∀ i, Adjusted (windows f i) (R i))
    (budget : EntryBudget P.pinwheelCompletion δ (axis j) (f j).flow r cost)
    (mass : (∫ z, cost z) ≤ H)
    (peak : (∫⁻ z, highCharge f R j (1 / x ^ 7) z) ≤
      ENNReal.ofReal ((4 * (S * x ^ 24) + H) * (p - 2 * (q * (1 / x ^ 6)))))
    (fixed : FixedLabels (f j).flow (f (!j)).flow L H T)
    (mu : MeasurableSet U) (cu : volume U ≤ ENNReal.ofReal (4 * H))
    (ok : ∀ z ∈ Icc l u, z ∉ U →
      (∀ t ∈ Icc 0 L, move (f j).flow y t z ∈ Icc 0 L) ∧
      (∀ right, τ < spanWidth P (axis j) (f j).flow p y right z) ∧
      ∃ W : Set ℝ, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal τ ∧
        Follows f R j p (q * (1 / x ^ 6)) (1 / x ^ 7) y z T W (cutStrip P (axis j) p y B)) :
    RunBand f R j p q y l u B H τ := by
  obtain ⟨_,_,flow⟩ := packing_flow
  have smooth := flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs
  have nb : 0 ≤ q * (1 / x ^ 6) := by positivity
  have pp : 0 < p := by linarith
  have hy := room (show y ∈ Icc (y - B) (y + B) by constructor <;> linarith)
  have hy' : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have first : ∀ z ∈ Icc l u, z ∉ U → ENNReal.ofReal (4 * (p - 2 * (q * (1 / x ^ 6)))) ≤
      highCharge f R j (1 / x ^ 7) ((f j).flow.label (z,y)) := by
    intro z hz out
    obtain ⟨inside,wide,W,mw,cw,good⟩ := ok z hz out
    exact (good.excursions hl hp hs start stop adj (by positivity) nb sep pt.le st room
      inside mw cw wide).1
  obtain ⟨V,mv,cv,get⟩ := remove_third (sub_pos.mpr sep) (by positivity) ph.le budget
    (smooth (axis j)).1 hy' mass length mu cu charge_measurable peak first
  refine ⟨T,fixed,V,mv,cv,?_⟩
  intro z hz out
  obtain ⟨free,fee⟩ := get z hz out
  obtain ⟨inside,wide,W,mw,cw,good⟩ := ok z hz free
  obtain ⟨paid,two⟩ := good.excursions hl hp hs start stop adj (by positivity) nb sep pt.le st room
    inside mw cw wide
  refine ⟨inside,?_,⟨paid,fee⟩,W,mw,cw,good,two fee⟩
  intro right
  refine ⟨wide right,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ τ + H)).mp
  rw [ENNReal.ofReal_add pt.le ph.le]
  exact (good.width pp (smooth (axis (!j))).1 fixed mw right).trans (add_le_add cw le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
