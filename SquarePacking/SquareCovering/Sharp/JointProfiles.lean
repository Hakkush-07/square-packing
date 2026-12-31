module

public import SquarePacking.SquareCovering.Sharp.PhysicalCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for both grids and all short windows in one sum -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection}

namespace AxisProfiles

variable {A : AxisProfiles t L δ d}

theorem Ready.axis_charge (D : A.Ready W T e N γ ρ η κ)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pe : 0 < e) (pn : 0 < N) (nt : 0 ≤ T)
    (μ : ℝ) {ν : ↥A.I → Measure ℝ} (law : VariationLaw A.F A.σ A.P (2 * T * e) ν) :
    A.lowCost W μ + A.highCost W μ + A.returns T e ν ≤
      ENNReal.ofReal ((1 + γ) / (1 - 5 * γ)) * A.price W T e +
        ENNReal.ofReal (25 * T * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) / N) := by
  rw [price,mul_add,add_assoc (ENNReal.ofReal _ * _)]
  exact add_le_add (D.grid_charge hp hs μ) (D.short_charge hp hs pe pn nt law)

end AxisProfiles

theorem joint_profiles {ε : ℝ} (he : 0 < ε) :
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
    ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ W T e N γ : ℝ}
      {V : AxisProfiles t L δ .vertical} {H : AxisProfiles t L δ .horizontal},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ ρ →
      V.Ready W T e N γ ρ η κ → H.Ready W T e N γ ρ η κ →
      V.FiniteProfiles W T e ∧ H.FiniteProfiles W T e ∧
        V.price W T e + H.price W T e ≤ ENNReal.ofReal ((2 + ε) * (n - L ^ 2 : ℝ)) := by
  obtain ⟨τ,ρ,η,κ,C,pk,budget⟩ := overlap_budget he
  refine ⟨τ,ρ,η,κ,C,pk,?_⟩
  intro n t L δ W T e N γ V H c hl opt hp small vert hor
  let Q := Sum.elim (V.windows W T e) (H.windows W T e)
  let R := Sum.elim V.work H.work
  have dis : Parallel Q := by
    rintro (i|i) (j|j) eq p x y
    · exact congrArg Sum.inl (vert.parallel i j eq p x y)
    · simp only [Q,Sum.elim_inl,Sum.elim_inr,V.direction,H.direction] at eq
      contradiction
    · simp only [Q,Sum.elim_inl,Sum.elim_inr,V.direction,H.direction] at eq
      contradiction
    exact congrArg Sum.inr (hor.parallel i j eq p x y)
  have ready : PaidWindows Q R ρ η κ := by
    rintro (i|i)
    · exact vert.paid i
    exact hor.paid i
  obtain ⟨price,fin⟩ := budget c hl opt hp small dis ready
  refine ⟨fun i => fin (.inl i),fun i => fin (.inr i),?_⟩
  rw [Fintype.sum_sum_type] at price
  rw [← V.price_eq,← H.price_eq]
  exact price

end SquarePacking.SquareCovering.Sharp
