module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunChain
public import SquarePacking.WastedSpace.SharpWaste.Gap.PairedSample
public import SquarePacking.WastedSpace.SharpWaste.Gap.ResetGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Discrete variation and the signed width tests on the retained chain -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}

/-- Each sign has this allowance in units of the return width.
The first index counts all transitions, the second only timed ones. -/
def variationBound (p S x η τ H E ε noise : ℝ) (steps timed : ℕ) :=
  let q := 1 - cos p
  shareBound (q * chainCap S x η τ E steps) (q * chainError τ H p E steps)
    (q * H) ε noise steps timed

/-- A record of the actual intervals and both clocks. Each gap is
tested once, without assigning it an integer or elapsed fine time. -/
structure MeasuredChain {v w : Point → ℝ} (F : TransverseFlow v s)
    (G : TransverseFlow w r) (y τ L : ℝ) (c : ℕ → ℝ) (W : ℕ → Bool → ℝ)
    (m : ℕ) (I : Finset ℕ) (side : Bool) (p S x η H E ε noise : ℝ)
    (U : ℕ → Snapshot L y τ) : Prop where
  sub : I ⊆ Finset.range m
  account : ChainExchange m W (fun i j => (1 - cos p) * gained F G U c i j)
    (fun i j => (1 - cos p) * withdrawn F G U c i j)
    ((1 - cos p) * chainCap S x η τ E m) ((1 - cos p) * chainError τ H p E m)
  ends : ∀ j, |W m j - W 0 j| ≤ (1 - cos p) * H
  ticks : PairedTicks I W side ε noise

/-- Finite form of (16). The other span pays for its share via the
opposite clock, on exactly the same transitions. -/
theorem MeasuredChain.variation {v w : Point → ℝ} {F : TransverseFlow v s}
    {G : TransverseFlow w r} {c : ℕ → ℝ} {W : ℕ → Bool → ℝ}
    {m : ℕ} {I : Finset ℕ} {side : Bool} {E ε noise : ℝ}
    {U : ℕ → Snapshot L y τ}
    (chain : MeasuredChain F G y τ L c W m I side p S x η H E ε noise U)
    (pe : 0 ≤ ε) (half : ε ≤ 1 / 2) (nn : 0 ≤ noise) :
    let g := fun i => (1 - cos p) * gained F G U c i side
    let d := fun i => (1 - cos p) * withdrawn F G U c i side
    let bound := variationBound p S x η τ H E ε noise m I.card
    (∑ i ∈ Finset.range m, g i) ≤ bound ∧ (∑ i ∈ Finset.range m, d i) ≤ bound ∧
      (∑ i ∈ Finset.range m, (g i + d i)) ≤ 2 * bound :=
  chain.account.share chain.sub side pe half nn chain.ends chain.ticks.2

theorem RunBudget.measured_chain (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (ns : 0 ≤ S) (ne : 0 ≤ η)
    (nt : 0 ≤ τ) (pp : 0 < p) (hy : y ∈ Icc 0 L) (pb : 0 < B)
    {t E : ℝ} (single : SingleHigh P.pinwheelCompletion δ t p)
    (nE : 0 ≤ E) (flux : (∫⁻ u,
      lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) u) ≤
        ENNReal.ofReal E)
    {m : ℕ} {z : ℕ → ℝ} (ord : Monotone z ∨ Antitone z)
    (obs : ∀ i ≤ m, ObservedRun f R j p q y B H τ T (z i))
    {I : Finset ℕ} {ε noise : ℝ} {side : Bool} (sub : I ⊆ Finset.range m)
    (ticks : PairedTicks I (fun i => bandWidths P (f j).flow j p y (z i)) side ε noise) :
    let F := (f (!j)).flow
    let G := (f j).flow
    let c := fun i => G.label (z i, y)
    let W := fun i => bandWidths P G j p y (z i)
    ∃ U : ℕ → Snapshot L y τ, (∀ i ≤ m, MatchesRun f R j p q y τ (z i) (U i)) ∧
      MeasuredChain F G y τ L c W m I side p S x η H E ε noise U := by
  intro F G c W
  obtain ⟨U,match',e⟩ := budget.chain hl hp cap sep ns ne nt pp hy pb single nE flux ord obs
  have nq := sub_nonneg.mpr (cos_le_one p)
  refine ⟨U,match',sub,e.rescale nq,?_,ticks⟩
  intro k'
  have left := (obs 0 (Nat.zero_le _)).2.1 k'
  have right := (obs m le_rfl).2.1 k'
  unfold W bandWidths
  rw [← mul_sub,abs_mul,abs_of_nonneg nq]
  apply mul_le_mul_of_nonneg_left _ nq
  exact abs_le.mpr ⟨by linarith [left.2,right.1],by linarith [left.1,right.2]⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
