module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Testing a short start at twice the block width -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

theorem ClockSection.block_starts {n g k m : ℕ} {L δ p x a r σ B w e ε ρ y l u : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection} {positive : Bool}
    (sec : ClockSection P δ p x a r σ B w ε positive d y l u)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (pa : 0 < a) (hu : r < 1) (one : 1 ≤ x)
    (grid : GridScale a (2 * (1 - r) / a ^ 2) ρ g k m)
    (acc : GridAccuracy a (2 * (1 - r) / a ^ 2) ρ e g k m)
    (se : σ ≤ ε) (pe : ε ∈ Ioc 0 e)
    (step : w ∈ Ioc 0 (x ^ 12)) (eq : w * (a / x ^ 12) = 1 / m)
    (large : 8 * ((2 * g * k + 1 : ℕ) : ℝ) / (10 * (2 * (1 - r) / a ^ 2 + 1) / m) ≤ x) :
    ShortSpans P δ p x y l u (2 * (g * (k / (m : ℝ)))) (10 * (2 * (1 - r) / a ^ 2 + 1) / m) d := by
  let S := 2 * (1 - r) / a ^ 2
  let η := 10 * (S + 1) / m
  let N := 2 * g * k + 1
  have pm := grid.period
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have ph : 0 < η := by unfold η; positivity
  have k' : m * ε ≤ m * e := mul_le_mul_of_nonneg_left pe.2 (Nat.cast_nonneg _)
  have mar : (N : ℝ) - m * (2 * (g * (k / (m : ℝ)))) ≤ m * η / (2 * (S + 1)) := by
    unfold N η
    push_cast
    field_simp
    linarith
  have big : 8 * N ≤ η * x ^ 12 :=
    (div_le_iff₀' ph).mp (large.trans (le_self_pow₀ one (by decide : 12 ≠ 0)))
  intro _ F start side
  exact sec.short hl hp cap pm (show 0 < N by unfold N; omega) pe.1 ph hu pa
    (se.trans (pe.2.trans acc.unit)) ((add_le_add le_rfl k').trans acc.arc)
    (k'.trans acc.test) mar (zero_lt_one.trans_le one) big ⟨step.1.le,step.2⟩ eq F start side

end SquarePacking.WastedSpace.SharpWaste.Gap
