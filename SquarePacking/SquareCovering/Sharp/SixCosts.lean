module

public import SquarePacking.SquareCovering.Sharp.JointProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The six costs of the covering comparison -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

/-- The finite form of (5.1). The first factor converts weight mass to
width. The second term pays for both sets of restarts. -/
def sixFactor (ε γ T N : ℝ) :=
  (1 + γ) / (1 - 5 * γ) * (2 + ε) + 50 * T * (diskArea 200).toReal / N

/-- Both directions share the thresholds and use one excess. The bounds
hold for every cut height and every choice of the two variation measures
satisfying the interval law for these profiles. -/
theorem six_costs {ε : ℝ} (he : 0 < ε) :
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
    ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ W T e N γ : ℝ}
      {V : AxisProfiles t L δ .vertical} {H : AxisProfiles t L δ .horizontal},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ ρ →
      0 < e → 0 < N → 0 ≤ T →
      V.Ready W T e N γ ρ η κ → H.Ready W T e N γ ρ η κ →
      V.FiniteProfiles W T e ∧ H.FiniteProfiles W T e ∧
        ∀ (μ : ℝ) {ν : ↥V.I → Measure ℝ} {νh : ↥H.I → Measure ℝ},
        VariationLaw V.F V.σ V.P (2 * T * e) ν → VariationLaw H.F H.σ H.P (2 * T * e) νh →
          (V.lowCost W μ + H.lowCost W μ) + (V.highCost W μ + H.highCost W μ) +
            (V.returns T e ν + H.returns T e νh) ≤
          ENNReal.ofReal (sixFactor ε γ T N * (n - L ^ 2 : ℝ)) := by
  obtain ⟨τ,ρ,η,κ,C,pk,profiles⟩ := joint_profiles he
  refine ⟨τ,ρ,η,κ,C,pk,?_⟩
  intro n t L δ W T e N γ V H c hl opt hp hd pe pn nt vert hor
  obtain ⟨fv,fh,sum⟩ := profiles c hl opt hp hd vert hor
  refine ⟨fv,fh,?_⟩
  intro μ ν νh v h
  have hs : δ ≤ Real.pi / 8 := by linarith [C.small,C.narrow,Real.two_le_pi]
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have pg := vert.taper
  have pm : 0 < 1 - 5 * γ := by linarith [vert.small]
  have cost := add_le_add (vert.axis_charge hp hs pe pn nt μ v)
    (hor.axis_charge hp hs pe pn nt μ h)
  conv at cost => rhs; rw [add_add_add_comm, ← mul_add]
  have priced := cost.trans (add_le_add (mul_le_mul_of_nonneg_left sum bot_le) le_rfl)
  apply le_trans (le_of_eq (by ac_rfl)) (priced.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold sixFactor; ring))

/-- Numerical separation of the three sources of error. For fixed T
the right hand side tends to two as ε and γ decrease and N increases. -/
theorem sixFactor_le {ε γ T N : ℝ} (he : 0 < ε) (se : ε ≤ 1)
    (pg : 0 < γ) (sg : γ ≤ ε / 100) (pn : 0 < N)
    (large : 50 * T * (diskArea 200).toReal ≤ ε * N) :
    sixFactor ε γ T N ≤ 2 + 3 * ε := by
  have width : (1 + γ) / (1 - 5 * γ) ≤ 1 + ε / 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right se pg.le]
  have jump := (div_le_iff₀ pn).mpr large
  unfold sixFactor
  nlinarith only [jump,mul_le_mul_of_nonneg_right width (show 0 ≤ 2 + ε by linarith),
    mul_le_mul_of_nonneg_left se he.le]

end SquarePacking.SquareCovering.Sharp
