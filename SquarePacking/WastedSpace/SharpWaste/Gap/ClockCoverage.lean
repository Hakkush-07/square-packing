module

public import SquarePacking.WastedSpace.SharpWaste.Gap.VariationTolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clock coverage after removing failed blocks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Lengths are in physical units. One block length is reserved for
the possible extra isolated survivor at the initial boundary. -/
structure CoverageScale (R l u len loss ρ : ℝ) : Prop where
  large : 0 < R
  positive : 0 < len
  small : ρ ≤ 1 / 100
  length : |u - l - R| ≤ ρ * R
  boundary : 3 * len ≤ ρ * R
  failed : 4 * loss ≤ ρ * R

namespace CoverageScale

variable {R l u len loss ρ ε rate : ℝ}

theorem room (a : CoverageScale R l u len loss ρ) : 4 * loss + 3 * len < u - l := by
  linarith only [(abs_le.mp a.length).1,a.boundary,a.failed,a.large,
    mul_le_mul_of_nonneg_right a.small a.large.le]

theorem counts (a : CoverageScale R l u len loss ρ)
    {b g : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes b g X))
    (lo : u - l - 2 * len ≤ b * len) (hi : b * len ≤ u - l)
    (sub : X ⊆ Finset.range b) (lost : len * X.card ≤ 4 * loss + len)
    (pr : 0 < rate) (eq : len * rate = g * ε) (pe : 0 ≤ ε) :
    C.m * ε ≤ 2 * (rate * R) ∧
      rate * R - 3 * (ρ * (rate * R)) ≤ (C.steps (stepStarts b g X)).card * ε := by
  have span : b * len ≤ 2 * R := by
    linarith only [hi,(abs_le.mp a.length).2,a.large,
      mul_le_mul_of_nonneg_right a.small a.large.le]
  have left : R - 3 * (ρ * R) ≤ ((b : ℝ) - X.card) * len := by
    linarith only [(abs_le.mp a.length).1,lo,lost,a.failed,a.boundary]
  have count : C.m ≤ b * g := by
    have bound := Finset.card_le_card (show stepNodes b g X ⊆ Finset.range (b * g + 1)
      from fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (node_range hi)))
    rw [C.length,Finset.card_range] at bound
    exact Nat.le_of_succ_le_succ bound
  have few : X.card ≤ b := (Finset.card_le_card sub).trans_eq (Finset.card_range _)
  constructor
  · apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) pe).trans
    rw [Nat.cast_mul,mul_assoc,← eq]
    linarith only [mul_le_mul_of_nonneg_right span pr.le]
  rw [C.blocks sub,Nat.cast_mul,Nat.cast_sub few,mul_assoc,← eq]
  linarith only [mul_le_mul_of_nonneg_right left pr.le]

end CoverageScale

theorem MeasuredChain.mesh {v w : Point → ℝ} {s r : ℝ}
    {F : TransverseFlow v s} {G : TransverseFlow w r}
    {b g : ℕ} {X : Finset ℕ} {C : NodeChain (stepNodes b g X)}
    {L y τ p S x η H E ε noise h T ρ : ℝ} {c : ℕ → ℝ} {W : ℕ → Bool → ℝ}
    {side : Bool} {U : ℕ → Snapshot L y τ}
    (chain : MeasuredChain F G y τ L c W C.m (C.steps (stepStarts b g X))
      side p S x η H E ε noise U)
    (scale : VariationScale p S x η H τ E ε noise h T ρ)
    (counts : C.m * ε ≤ 2 * T ∧
      T - 3 * (ρ * T) ≤ (C.steps (stepStarts b g X)).card * ε)
    (pg : 0 < g) (nn : 0 ≤ noise) (length : g * ε ≤ h) :
    ∃ M : Mesh h T ε, C.realizes M
      (fun i => (1 - Real.cos p) * gained F G U c i side)
      (fun i => (1 - Real.cos p) * withdrawn F G U c i side) := by
  obtain ⟨time,cost,errors⟩ := scale.allowances counts.1 counts.2
  exact C.mesh pg scale.mesh.le (scale.fine.trans (scale.small.trans (by norm_num))) nn
    length chain.account side chain.ends chain.ticks time cost errors

end SquarePacking.WastedSpace.SharpWaste.Gap
