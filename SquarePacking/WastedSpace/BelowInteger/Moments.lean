module

public import SquarePacking.WastedSpace.SharpWaste.FieldMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilt moments at the scale of a shrinking shortfall

For side q x³⁰ and budget M q x¹⁸, both moment bounds retain a factor
q². The endpoint term in the second moment uses only q x⁹ ≥ 1.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace SquarePacking.WastedSpace.BelowInteger

open SharpWaste

variable {x q M E n : ℝ}

private theorem grow (hx : 1 ≤ x) (pq : 0 < q) (big : 1 ≤ q * x ^ 9)
    {j k : ℕ} (le : j + 9 ≤ k) : q * x ^ j ≤ q ^ 2 * x ^ k := by
  calc
    _ ≤ q * x ^ j * (q * x ^ 9) := le_mul_of_one_le_right (by positivity) big
    _ = q ^ 2 * x ^ (j + 9) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx le) (sq_nonneg _)

private theorem first {A C : ℝ} (hx : 1 ≤ x) (pq : 0 < q) (pm : 0 < M)
    (big : 1 ≤ q * x ^ 9) (hc : 0 < C) (he : E ≤ M * q * x ^ 18)
    (hn : n ≤ q * x ^ 30 * (q * x ^ 30)) :
    5 * (n * (x ^ 8)⁻¹ ^ 2 + A * (M * q * x ^ 18) ^ 2 / (x ^ 8)⁻¹) + 2 * C * E ≤
      (5 * (1 + A * M ^ 2) + 2 * C * M) * (q ^ 2 * x ^ 44) := by
  have px := zero_lt_one.trans_le hx
  rw [mul_assoc] at he
  have h := he.trans (mul_le_mul_of_nonneg_left
    (grow hx pq big (by decide : 18 + 9 ≤ 44)) pm.le)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left h (by positivity)))
  exact le_of_eq (by field_simp)

private theorem second {B C l : ℝ} (hx : 1 ≤ x) (pq : 0 < q) (hm : 1 ≤ M)
    (big : 1 ≤ q * x ^ 9) (hc : 0 < C) (he : E ≤ M * q * x ^ 18)
    (hn : n ≤ q * x ^ 30 * (q * x ^ 30)) (hl : 0 < l) (hu : l ≤ 1) :
    16 * n / (M * q * x ^ 18) ^ 4 + B * (M * q * x ^ 18) ^ 2 * (l / x ^ 6) +
      2 * (l / x ^ 6) ^ 2 * C * E ≤
    B * M ^ 2 * (l * q ^ 2 * x ^ 30) + (16 + 2 * C * M) * (q ^ 2 * x ^ 24) := by
  have px := zero_lt_one.trans_le hx
  have pm := zero_lt_one.trans_le hm
  have head : 16 * n / (M * q * x ^ 18) ^ 4 ≤ 16 * (q ^ 2 * x ^ 24) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 16 * (q * x ^ 30 * (q * x ^ 30)) := by linarith
      _ ≤ 16 * (q * x ^ 30 * (q * x ^ 30)) * (M * (q * x ^ 9)) ^ 4 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hm big))
      _ = _ := by ring
  have last : 2 * (l / x ^ 6) ^ 2 * C * E ≤ 2 * C * M * (q ^ 2 * x ^ 24) := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (l / x ^ 6) ^ 2 * C)).trans
    calc
      _ ≤ 2 * (1 / x ^ 6) ^ 2 * C * (M * q * x ^ 18) := by gcongr
      _ = 2 * C * M * (q * x ^ 6) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (grow hx pq big (by decide)) (by positivity)
  have eq : B * (M * q * x ^ 18) ^ 2 * (l / x ^ 6) = B * M ^ 2 * (l * q ^ 2 * x ^ 30) := by
    field_simp
  linarith only [head,last,eq]

/-- The first moment is small on the scale of the long sections. The
contribution of small tilts to the energy is O(l + x⁻⁶) relative to q² x³⁰. -/
theorem tilt_moments {M : ℝ} (hm : 1 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {x q : ℝ}, 1 ≤ x → 0 < q → 1 ≤ q * x ^ 9 →
      ∀ P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30), P.waste ≤ M * q * x ^ 18 →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      let g := fun z => ‖capField P.pinwheelCompletion δ z‖
      let f := capVelocity P.pinwheelCompletion δ
      (∫ z, g z + |f z|) ≤ C * (q ^ 2 * x ^ 44) ∧
      ∀ {l : ℝ}, 0 < l → l ≤ 1 →
        (∫ z, min (g z) (l ^ 2 / x ^ 12) ^ 2) ≤ C * (l * q ^ 2 * x ^ 30 + q ^ 2 * x ^ 24) := by
  obtain ⟨A,B,C,ha,hb,hc,est⟩ := smoothed_moment_bound
  have pm := zero_lt_one.trans_le hm
  let F := 5 * (1 + A * M ^ 2) + 2 * C * M
  let S := B * M ^ 2
  let T := 16 + 2 * C * M
  have pf : 0 < F := by unfold F; positivity
  have ps : 0 < S := by unfold S; positivity
  have pt : 0 < T := by unfold T; positivity
  refine ⟨F + S + T,by positivity,?_⟩
  intro n x q hx pq big P he δ hp hs g f
  have px := zero_lt_one.trans_le hx
  have pl : 0 ≤ q * x ^ 30 := by positivity
  have hn := P.card_le_area pl pl
  rw [Fintype.card_fin] at hn
  obtain ⟨_,one,two⟩ := est P pl he (by positivity) hp hs
  constructor
  · have ht : 1 ≤ M * q * x ^ 18 * (x ^ 8)⁻¹ := by
      rw [show M * q * x ^ 18 * (x ^ 8)⁻¹ = M * (q * x ^ 9) * x by field_simp]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm big) hx
    exact ((one (by positivity) ht).trans (first hx pq pm big hc he hn)).trans
      (mul_le_mul_of_nonneg_right (show F ≤ F + S + T by linarith) (by positivity))
  intro l hl hu
  rw [show l ^ 2 / x ^ 12 = (l / x ^ 6) ^ 2 by rw [div_pow, ← pow_mul]]
  apply ((two (s := l / x ^ 6) (by positivity)).2.trans
    (second hx pq hm big hc he hn hl hu)).trans
  change S * _ + T * _ ≤ _
  rw [mul_add (F + S + T)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end SquarePacking.WastedSpace.BelowInteger
