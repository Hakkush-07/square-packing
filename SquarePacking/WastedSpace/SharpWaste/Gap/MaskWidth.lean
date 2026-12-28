module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Total discarded width at off endpoints, with both ends of each gap -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)


private theorem mask_scale {N a κ : ℝ} (px : 0 < x) (pa : 0 < a)
    (pk : 0 < stride) (pm : 0 < m) (nn : 0 ≤ N) (np : 0 ≤ τ)
    (cost : τ ≤ κ / (m * a))
    (count : N * (stride / (m : ℝ)) ≤ 2 * (a / x ^ 12 * (S * x ^ 24))) :
    N * (4 * (τ * x ^ 12)) ≤ 8 * κ * S * x ^ 24 := by
  have one : (1 : ℝ) ≤ stride := by exact_mod_cast pk
  have nk := (mul_nonneg np (by positivity : 0 ≤ (m : ℝ) * a)).trans
    ((le_div_iff₀ (by positivity)).mp cost)
  have small : τ * x ^ 12 ≤ stride / (m : ℝ) * (κ * x ^ 12 / a) := by
    apply (mul_le_mul_of_nonneg_right (cost.trans
      (le_mul_of_one_le_left (by positivity) one)) (by positivity : 0 ≤ x ^ 12)).trans_eq
    field_simp
  calc
    _ ≤ 4 * (N * (stride / (m : ℝ))) * (κ * x ^ 12 / a) := by
      linarith only [mul_le_mul_of_nonneg_left small nn]
    _ ≤ 4 * (2 * (a / x ^ 12 * (S * x ^ 24))) * (κ * x ^ 12 / a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count (by norm_num)) (by positivity)
    _ = _ := by field_simp; ring

/-- Any subset of observed transitions. The estimate counts both
ends, even if the same leaf is used again on the following step. -/
theorem BandMesh.mask_width {a κ u' : ℝ} (px : 0 < x) (pa : 0 < a)
    (pk : 0 < stride) (pm : 0 < m) (np : 0 ≤ u')
    (cost : u' ≤ κ / (m * a)) (eq : τ = u' * x ^ 12) (scale : rate = a / x ^ 12)
    (I : Finset ℕ) (sub : I ⊆ Finset.range Msh.nodes.m) :
    (∑ _i ∈ I, (2 * ENNReal.ofReal τ + 2 * ENNReal.ofReal τ)) ≤
      ENNReal.ofReal (8 * κ * S * x ^ 24) := by
  subst rate τ
  have count := Msh.count
  have size : I.card ≤ Msh.nodes.m := (Finset.card_le_card sub).trans_eq (Finset.card_range _)
  rw [Finset.sum_const,nsmul_eq_mul,← add_mul,← ENNReal.ofReal_natCast,
    show (2 : ℝ≥0∞) + 2 = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)).trans
    (mask_scale px pa pk pm (by positivity) np cost count)

end SquarePacking.WastedSpace.SharpWaste.Gap
