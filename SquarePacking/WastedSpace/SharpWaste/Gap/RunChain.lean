module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ChainExchange
public import SquarePacking.WastedSpace.SharpWaste.Gap.AngleFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical exchange on a monotone chain of observed runs -/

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

/-- In physical length units. E is the total transverse flux allowance. -/
def chainCap (S x η τ E : ℝ) (m : ℕ) :=
  (4 * (S * x ^ 24) + η * x ^ 24) + 2 * (m * (4 * τ) + 26 * E)

def chainError (τ H p E : ℝ) (m : ℕ) :=
  m * (2 * widthSlack τ H (4 * p)) + E

/-- The same interval on each shared leaf is used as both an arrival
and a departure. There is no bound on the length of an individual step. -/
theorem RunBudget.chain (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (ns : 0 ≤ S) (ne : 0 ≤ η)
    (nt : 0 ≤ τ) (pp : 0 < p) (hy : y ∈ Icc 0 L) (pb : 0 < B)
    {t E : ℝ} (single : SingleHigh P.pinwheelCompletion δ t p)
    (nE : 0 ≤ E) (flux : (∫⁻ u,
      lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) u) ≤
        ENNReal.ofReal E)
    {m : ℕ} {z : ℕ → ℝ} (ord : Monotone z ∨ Antitone z)
    (obs : ∀ i ≤ m, ObservedRun f R j p q y B H τ T (z i)) :
    let F := (f (!j)).flow
    let G := (f j).flow
    let c := fun i => G.label (z i, y)
    let W := fun i side => spanWidth P (axis j) G p y side (z i)
    ∃ U : ℕ → Snapshot L y τ, (∀ i ≤ m, MatchesRun f R j p q y τ (z i) (U i)) ∧
      ChainExchange m W (gained F G U c) (withdrawn F G U c)
        (chainCap S x η τ E m) (chainError τ H p E m) := by
  intro F G c W
  choose U good using fun i => (obs _ (min_le_right i m)).snapshot pp hy pb
  have use (i) (hi : i ≤ m) : MatchesRun f R j p q y τ (z i) (U i) := by
    simpa only [min_eq_left hi] using good i
  have oc : Monotone c ∨ Antitone c :=
    ord.imp ((ordered_labels G y).monotone.comp) ((ordered_labels G y).monotone.comp_antitone)
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  refine ⟨U,use,chain_exchange (matched_transverse f hl hp cap j)
    (single_velocity hl hp hs pp single (axis j)) nt oc
    (fun i hi => ⟨(use i hi).1,(obs i hi).2.1⟩) nE flux (by unfold chainCap; positivity) ?_⟩
  have bound := budget.partition hl hp cap sep (separated_chain ord (Finset.range m))
    U (fun i => U (i + 1)) (fun i hi =>
      ⟨use _ (Finset.mem_range.mp hi).le,use _ (Finset.mem_range.mp hi)⟩)
  apply bound.trans
  rw [Finset.card_range,chainCap,ENNReal.ofReal_add
    (show 0 ≤ 4 * (S * x ^ 24) + η * x ^ 24 by positivity) (by positivity)]
  apply add_le_add le_rfl
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right flux _)) _

end SquarePacking.WastedSpace.SharpWaste.Gap
