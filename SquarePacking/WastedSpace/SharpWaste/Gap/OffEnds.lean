module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OffSlope
public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section errors of the full phase rate at the two ends of missing strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

variable {v w : Point → ℝ} {s r τ cut a b : ℝ}
    {F : TransverseFlow v s} {G : TransverseFlow w r}
    {A : Snapshot L cut τ} {Q : Set Point} {X : Set ℝ} {e : ℝ≥0∞}

/-- Pay a width on which the full rate may be large. This can be a
trace exception or a short selected interval in its entirety. -/
def OffEnd (P : Packing (Fin n) L L) (G : TransverseFlow w r)
    (δ σ a : ℝ) (X : Set ℝ) (e : ℝ≥0∞) :=
  ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ e ∧
    ∀ x ∈ X, x ∉ U → |capVelocity P.pinwheelCompletion δ (onLeaf G a x)| ≤ 3 * σ

theorem off_selected (P : Packing (Fin n) L L) (G : TransverseFlow w r) (δ σ a : ℝ) (X : Set ℝ) :
    OffEnd P G δ σ a X (volume X) :=
  ⟨toMeasurable volume X,measurableSet_toMeasurable ..,(measure_toMeasurable ..).le,
    fun _ hx out => (out (subset_toMeasurable _ _ hx)).elim⟩

theorem HistoryTrace.off_end (trace : HistoryTrace P .vertical p G a A Q)
    (clear : OffSlope P δ σ p Q)
    (inside : X ⊆ Icc 0 L) (off : Disjoint X (A.run false ∪ A.run true)) :
    OffEnd P G δ σ a X (2 * ENNReal.ofReal τ) := by
  obtain ⟨U,mu,cu,ok⟩ := trace
  refine ⟨U,mu,cu,?_⟩
  intro x hx good
  obtain ⟨board,safe,eq⟩ := ok x (inside hx) good
  exact clear _ board safe (eq.trans (indicator_of_notMem (disjoint_left.mp off hx) _))

theorem OffEnd.excess (near : OffEnd P G δ σ a X e)
    (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (slow : ∀ z, |w z| ≤ 4 * |γ|) (mx : MeasurableSet X) :
    (∫⁻ x in X, sectionExcess G (phaseSource P γ δ) (48 * |γ| ^ 2 * σ) a x) ≤
      ENNReal.ofReal (80 * |γ| ^ 3) * e := by
  obtain ⟨U,mu,cu,ok⟩ := near
  have ps := shape.1
  let f := U.indicator fun _ => ENNReal.ofReal (80 * |γ| ^ 3)
  have cost : (∫⁻ x, f x) ≤ ENNReal.ofReal (80 * |γ| ^ 3) * e := by
    unfold f
    rw [lintegral_indicator mu,setLIntegral_const]
    exact mul_le_mul_right cu _
  apply le_trans _ ((setLIntegral_le_lintegral X _).trans cost)
  apply setLIntegral_mono' mx
  · intro x hx
    unfold sectionExcess endRate f
    rw [abs_mul]
    by_cases bad : x ∈ U
    · rw [indicator_of_mem bad]
      apply ENNReal.ofReal_le_ofReal
      apply (sub_le_self _ (by positivity : 0 ≤ 48 * |γ| ^ 2 * σ)).trans
      exact (mul_le_mul (slow _) (shape.full_size hl hs _) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    rw [indicator_of_notMem bad]
    rw [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero]
    apply sub_nonpos.mpr
    have small := shape.off_size (ok x hx bad)
    exact (mul_le_mul (slow _) small (abs_nonneg _) (by positivity)).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
