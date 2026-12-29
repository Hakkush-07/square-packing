module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Parameters for one jump

For the jth cutoff use s = 1/j. The low tilt is s² e, the high
tilt is e/s², and the shift has length s⁴/e². -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

variable {s z D : ℝ}

theorem jump_scale (pos : 0 < s) (small : 3 * s ≤ 1)
    (lo : s ^ 2 ≤ z) (hi : z * s ^ 2 ≤ 1) (pd : 0 < D) (eq : D ^ 2 = 8 * z) :
    2 * s ≤ D ∧ D * s ≤ 3 ∧ 2 * s ^ 2 < D ∧ D * s ^ 2 < 1 ∧ z * s ^ 4 < 1 / 8 := by
  have large : 2 * s ≤ D := by nlinarith
  have upper : D * s < 3 := by
    nlinarith only [congrArg (· * s ^ 2) eq, hi, sq_nonneg (D * s - 3)]
  refine ⟨large, upper.le, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [mul_lt_mul_of_pos_right upper pos]
  · rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s)]

/-- Real coefficients after multiplying the gain inequality by
32/(D λ). The contribution to V includes both peak removals. -/
theorem coefficients {e E R : ℝ}
    (pos : 0 < s) (small : 3 * s ≤ 1) (lo : s ^ 2 ≤ z) (hi : z * s ^ 2 ≤ 1)
    (pd : 0 < D) (eq : D ^ 2 = 8 * z) (pe : 0 < e) (pE : 0 < E) (side : R = E / e) :
    let lam := s ^ 4
    let h := lam / e ^ 2
    let H := e / s ^ 2
    let b := s ^ 2 * e
    let p := z * lam
    let k := 32 / (D * lam)
    k * p = 4 * D ∧
    k * (p / (D * e) * (E / 2)) = 2 * R ∧
    k * ((D * e / 8 + b / 2) * (h * E / 4)) ≤ (1 + 2 * s) * R ∧
    k * (p * (E / H) + (2 * b + 4 * p * H) * (h * E)) ≤ 104 * s * R := by
  intro lam h H b p k
  obtain ⟨lower, upper, -⟩ := jump_scale pos small lo hi pd eq
  have short : (D + 4 * s ^ 2) / D ≤ 1 + 2 * s := by
    rw [div_le_iff₀ pd]
    nlinarith
  have coarse : 32 * (2 + 5 * z) * s ^ 2 / D ≤ 104 * s := by
    rw [div_le_iff₀ pd]
    nlinarith only [congrArg (· * s ^ 2) eq, mul_le_mul_of_nonneg_left lower pos.le,
      mul_le_mul_of_nonneg_right upper (mul_pos pd pos).le,
      mul_nonneg (show 0 ≤ z by nlinarith) (sq_nonneg s)]
  have pr : 0 < R := side.symm ▸ div_pos pE pe
  refine ⟨?_,?_,?_,?_⟩
  · unfold k p lam
    field_simp
    linarith
  · unfold k p lam
    rw [side]
    field_simp
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_right short pr.le)
    apply le_of_eq
    unfold k b h lam
    rw [side]
    field_simp
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_right coarse pr.le)
  apply le_of_eq
  unfold k p H b h lam
  rw [side]
  field_simp
  ring

end SquarePacking.Deficiency.WallPrice
