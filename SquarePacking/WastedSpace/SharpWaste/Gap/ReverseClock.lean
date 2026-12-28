module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Requiring both signed clocks on one displacement -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- At the terminal leaf the opposite clock runs back through
the same microsteps. This test only costs k translates of the original
exceptional set. -/
def BackwardTest (l u v ε : ℝ) (k m : ℕ) (D : ℝ → ℝ) (z : ℝ) :=
  z ∈ Icc l u → z - k * v ∈ Icc l u →
  ∃ w : ℤ, |D (z - k * v) - D z - (k / (m : ℝ) + w)| ≤ k * ε

theorem ClockSection.reverse_test {n k m : ℕ} {L δ p x a r σ B h ε y l u s : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection} {positive : Bool}
    (sec : ClockSection P δ p x a r σ B h ε positive d y l u)
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (start : s ≤ -5) (side : Bool)
    (eq : h * (a / x ^ 12) = 1 / m) :
    let v := clockShift d side positive h
    let D := fun z => (1 - cos p) * spanWidth P d F p y (!side) z
    OffLines (k * (ε * x ^ 24)) (BackwardTest l u v ε k m D) := by
  intro v D
  obtain ⟨U,mu,cu,tick⟩ := sec.2.2.2 F start
  have neg : clockShift d (!side) positive h = -v := by
    unfold v
    cases side <;> simp [clock_opposite]
  have step (z) (hz : z ∈ Icc l u) (out : z ∉ U) :
      ∃ w : ℤ, |D (z + -v) - D z - (1 / (m : ℝ) + w)| ≤ ε := by
    obtain ⟨w,ok⟩ := tick z hz out (!side)
    refine ⟨w,?_⟩
    unfold D
    rw [← mul_sub,← eq,← neg]
    exact ok
  let V := fun i : ℕ => (fun z : ℝ => z + i * (-v)) ⁻¹' U
  refine ⟨⋃ i ∈ Finset.range k, V i,(Finset.range k).measurableSet_biUnion
    (fun i _ => (measurable_id'.add_const _) mu),?_,?_⟩
  · apply (measure_biUnion_finset_le ..).trans
    simp only [V,measure_preimage_add_right,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact mul_le_mul_right cu _
  intro z out hz stop
  rw [show z - k * v = z + k * (-v) by ring] at stop ⊢
  exact clock_sum step k hz stop (fun i hi hit => out
    (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hit⟩))

def PairedTicks (A : Finset ℕ) (D : ℕ → Bool → ℝ) (side : Bool) (ε η : ℝ) :=
  (∀ i ∈ A, ∃ w : ℤ, |D (i + 1) side - D i side - (ε + w)| ≤ η) ∧
  (∀ i ∈ A, ∃ w : ℤ, |D i (!side) - D (i + 1) (!side) - (ε + w)| ≤ η)

end SquarePacking.WastedSpace.SharpWaste.Gap
