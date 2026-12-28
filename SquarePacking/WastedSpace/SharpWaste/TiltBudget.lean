module

public import SquarePacking.WastedSpace.SharpWaste.SmoothedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two scales of the straight-section argument

Write the board side as x¹⁵, so e = x⁻³ and d = x⁻⁶. The remainder
after division by the side is at most a constant times x⁻¹²,
uniformly in the low-energy cutoff λ²d.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem first_scale {x M A C E n : ℝ} (hx : 1 ≤ x) (hm : 1 ≤ M)
    (hc : 0 < C) (he : E ≤ M * x ^ 9) (hn : n ≤ x ^ 15 * x ^ 15) :
    5 * (n * (x ^ 4)⁻¹ ^ 2 + A * (M * x ^ 9) ^ 2 / (x ^ 4)⁻¹) + 2 * C * E ≤
    (5 * (1 + A * M ^ 2) + 2 * C * M) * x ^ 22 := by
  have hp : 0 < x := by linarith
  have h := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 9 ≤ 22)) (by linarith))
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left h (by positivity)))
  exact le_of_eq (by field_simp)

private theorem second_scale {x M B C E n l : ℝ} (hx : 1 ≤ x) (hm : 1 ≤ M)
    (hc : 0 < C) (he : E ≤ M * x ^ 9) (hn : n ≤ x ^ 15 * x ^ 15)
    (hl : 0 < l) (hl' : l ≤ 1) :
    16 * n / (M * x ^ 9) ^ 4 + B * (M * x ^ 9) ^ 2 * (l / x ^ 3) +
      2 * (l / x ^ 3) ^ 2 * C * E ≤
    B * M ^ 2 * l * x ^ 15 + (16 + 2 * C * M) * x ^ 3 := by
  have hp : 0 < x := by linarith
  have mp : 0 < M := by linarith
  have head : 16 * n / (M * x ^ 9) ^ 4 ≤ 16 * x ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 16 * (x ^ 15 * x ^ 15) := by linarith
      _ ≤ 16 * x ^ 39 * M ^ 4 := by
        rw [← pow_add]
        apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by norm_num)
      _ = _ := by ring
  have last : 2 * (l / x ^ 3) ^ 2 * C * E ≤ 2 * C * M * x ^ 3 := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (l / x ^ 3) ^ 2 * C)).trans
    calc
      _ ≤ 2 * (1 / x ^ 3) ^ 2 * C * (M * x ^ 9) := by gcongr
      _ = _ := by field_simp
  have eq : B * (M * x ^ 9) ^ 2 * (l / x ^ 3) = B * M ^ 2 * l * x ^ 15 := by field_simp
  linarith only [head, last, eq]

/-- Finite estimates at the two cutoffs in (2.2). The energy inequality
also controls the integral restricted to g ≤ λ²/x⁶. -/
theorem straight_section_moments (M : ℝ) (hm : 1 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {x : ℝ}, 1 ≤ x → ∀ P : Packing (Fin n) (x ^ 15) (x ^ 15),
      P.waste ≤ M * x ^ 9 → ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      let g := fun z => ‖capField P.pinwheelCompletion δ z‖
      let f := capVelocity P.pinwheelCompletion δ
      (∫ z, g z + |f z|) ≤ C * x ^ 22 ∧
      ∀ {l : ℝ}, 0 < l → l ≤ 1 →
        (∫ z, min (g z) (l ^ 2 / x ^ 6) ^ 2) ≤ C * (l * x ^ 15 + x ^ 3) := by
  obtain ⟨A, B, C, ha, hb, hc, est⟩ := smoothed_moment_bound
  have mp : 0 < M := by linarith
  let F := 5 * (1 + A * M ^ 2) + 2 * C * M
  let S := B * M ^ 2
  let T := 16 + 2 * C * M
  have pf : 0 < F := by unfold F; positivity
  have ps : 0 < S := by unfold S; positivity
  have pt : 0 < T := by unfold T; positivity
  refine ⟨F + S + T, by positivity, ?_⟩
  intro n x hx P he δ hp hs g f
  have xp : 0 < x := by linarith
  have xl : 0 ≤ x ^ 15 := by positivity
  have hn := P.card_le_area xl xl
  rw [Fintype.card_fin] at hn
  obtain ⟨_, one, two⟩ := est P xl he (by positivity) hp hs
  constructor
  · have ht : 1 ≤ M * x ^ 9 * (x ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_right₀ hx (by decide : 4 ≤ 9)).trans
        (le_mul_of_one_le_left (by positivity) hm)
    exact ((one (by positivity) ht).trans (first_scale hx hm hc he hn)).trans
      (mul_le_mul_of_nonneg_right (show F ≤ F + S + T by linarith) (by positivity))
  intro l hl hu
  have eq : l ^ 2 / x ^ 6 = (l / x ^ 3) ^ 2 := by rw [div_pow, ← pow_mul]
  rw [eq]
  apply ((two (s := l / x ^ 3) (by positivity)).2.trans
    (second_scale hx hm hc he hn hl hu)).trans
  change S * l * x ^ 15 + T * x ^ 3 ≤ _
  rw [mul_assoc, mul_add (F + S + T)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end SquarePacking.WastedSpace.SharpWaste
