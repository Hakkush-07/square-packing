module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SignedExchange
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the signed errors over a sampled chain -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def gained (F : TransverseFlow v s) (G : TransverseFlow w r)
    {L cut τ : ℝ} (U : ℕ → Snapshot L cut τ) (c : ℕ → ℝ) (i : ℕ) (side : Bool) :=
  (gainMass F G (U i) (U (i + 1)) (c i) (c (i + 1)) side).toReal

def withdrawn (F : TransverseFlow v s) (G : TransverseFlow w r)
    {L cut τ : ℝ} (U : ℕ → Snapshot L cut τ) (c : ℕ → ℝ) (i : ℕ) (side : Bool) :=
  (dropMass F G (U i) (U (i + 1)) (c i) (c (i + 1)) side).toReal

/-- D is the physical width on the retained leaf. Each gap contributes
one term in both sums. -/
structure ChainExchange (n : ℕ) (D g d : ℕ → Bool → ℝ) (cap err : ℝ) : Prop where
  positive : ∀ i j, 0 ≤ g i j
  deleted : ∀ i j, 0 ≤ d i j
  joint : ∑ i ∈ Finset.range n, ∑ j, (g i j + d i j) ≤ cap
  signed : ∀ j, ∑ i ∈ Finset.range n, |g i j - d i j - (D (i + 1) j - D i j)| ≤ err

theorem chain_exchange {n : ℕ} {L cut τ V H E cap : ℝ}
    {U : ℕ → Snapshot L cut τ} {c : ℕ → ℝ} {D : ℕ → Bool → ℝ}
    (h : TransversePair F G) (speed : ∀ z, |w z| ≤ V) (nt : 0 ≤ τ)
    (ord : Monotone c ∨ Antitone c)
    (match' : ∀ i ≤ n, WidthMatch (U i) (D i) ∧ ∀ j, D i j ∈ Ioc τ (τ + H))
    (ne : 0 ≤ E) (flux : (∫⁻ t, lineFlux v t) ≤ ENNReal.ofReal E)
    (pc : 0 ≤ cap)
    (joint : (∑ i ∈ Finset.range n, ∑ j, (gainMass F G (U i) (U (i + 1)) (c i) (c (i + 1)) j +
      dropMass F G (U i) (U (i + 1)) (c i) (c (i + 1)) j)) ≤ ENNReal.ofReal cap) :
    ChainExchange n D (gained F G U c) (withdrawn F G U c)
      cap (n * (2 * widthSlack τ H V) + E) := by
  let I := Finset.range n
  let cost := fun i => ∫⁻ y, leafFlux F G (c i) (c (i + 1)) y
  have sum : ∑ i ∈ I, cost i ≤ ENNReal.ofReal E :=
    (h.leaf_flux_sum (separated_chain ord I)).trans flux
  have fin (i) (hi : i ∈ I) : cost i ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (f := cost) (fun _ _ => zero_le) hi).trans sum)
  have step (i) (hi : i ∈ I) (j : Bool) := signed_exchange h speed nt
    (match' i (Finset.mem_range.mp hi).le).2 (match' _ (Finset.mem_range.mp hi)).2
    (match' i (Finset.mem_range.mp hi).le).1 (match' _ (Finset.mem_range.mp hi)).1
    (c i) (c (i + 1)) j (fin i hi)
  refine ⟨fun _ _ => ENNReal.toReal_nonneg,fun _ _ => ENNReal.toReal_nonneg,?_,?_⟩
  · have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top joint
    rw [ENNReal.toReal_ofReal pc,ENNReal.toReal_sum] at bound
    · apply le_trans _ bound
      apply Finset.sum_le_sum
      intro i hi
      have finite (j) := ENNReal.add_ne_top.mpr ⟨(step i hi j).1,(step i hi j).2.1⟩
      rw [ENNReal.toReal_sum (fun j _ => finite j)]
      apply Finset.sum_le_sum
      intro j _
      rw [ENNReal.toReal_add (step i hi j).1 (step i hi j).2.1]
      exact le_rfl
    intro i hi
    exact ENNReal.sum_ne_top.mpr fun j _ =>
      ENNReal.add_ne_top.mpr ⟨(step i hi j).1,(step i hi j).2.1⟩
  intro j
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top sum
  rw [ENNReal.toReal_sum fin,ENNReal.toReal_ofReal ne] at bound
  apply (Finset.sum_le_sum fun i hi => (step i hi j).2.2).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  exact add_le_add le_rfl bound

end SquarePacking.WastedSpace.SharpWaste.Gap
