module

public import SquarePacking.WastedSpace.SharpWaste.LongWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform bounds for long windows on the waste scale

Write L = x³⁰ and e = x⁻⁶. The width allowance is O(x²³),
smaller than the transverse comparison scale x²⁴. The threshold
x⁻³ is uniform over all windows of launch width at most x².
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private def flatCoeff (C M : ℝ) :=
  80 * M + 400 * M ^ 2 * (1 + 2 * Real.pi * (C + 40 * M))

private theorem long_error {C M x : ℝ} (hc : 0 < C) (hm : 0 < M) (hx : 1 ≤ x) :
    (1 / x ^ 6) ^ 2 * flatError C (10 * M / (1 / x ^ 6)) (1 / x ^ 4) x ≤ flatCoeff C M / x := by
  have xp : 0 < x := by linarith
  calc
    _ = (80 * M + 400 * M ^ 2 *
        (1 / x ^ 3 + 2 * Real.pi * (C / x ^ 2 + 40 * M / x))) / x := by
      unfold flatError
      field_simp
      ring
    _ ≤ _ := by
      have a : 1 / x ^ 3 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hx)
      have b : C / x ^ 2 ≤ C := div_le_self hc.le (one_le_pow₀ hx)
      have c : 40 * M / x ≤ 40 * M := div_le_self (by positivity) hx
      unfold flatCoeff
      gcongr

private theorem long_width {A M K x E T q : ℝ} (pa : 0 < A) (pm : 0 < M) (pk : 0 < K)
    (hx : 1 ≤ x) (up : T ≤ x ^ 2) (pq : 0 < q) (enough : 1 ≤ q * x ^ 9)
    (ne : 0 ≤ E) (cost : E ≤ K * q * x ^ 18) :
    let S := (20 * M + 1) * x ^ 6
    A * E / (1 / x ^ 4) + 2 * S * (A * E) / x + 2 * T * (A * E) / (1 / x ^ 3) +
      2 * S + 3 * (A * E) ≤ ((8 + 40 * M) * (A * K) + 2 * (20 * M + 1)) * q * x ^ 23 := by
  intro S
  have xp : 0 < x := by linarith
  have ps : 0 < S := by unfold S; positivity
  calc
    _ ≤ A * (K * q * x ^ 18) / (1 / x ^ 4) + 2 * S * (A * (K * q * x ^ 18)) / x +
        2 * x ^ 2 * (A * (K * q * x ^ 18)) / (1 / x ^ 3) + 2 * S + 3 * (A * (K * q * x ^ 18)) := by
      gcongr
    _ = A * K * q * x ^ 22 + (4 + 40 * M) * (A * K) * q * x ^ 23 +
        2 * (20 * M + 1) * x ^ 6 + 3 * (A * K) * q * x ^ 18 := by
      unfold S
      field_simp
      ring
    _ ≤ _ := by
      have eq : ((8 + 40 * M) * (A * K) + 2 * (20 * M + 1)) * q * x ^ 23 =
          A * K * q * x ^ 23 + (4 + 40 * M) * (A * K) * q * x ^ 23 +
          2 * (20 * M + 1) * (q * x ^ 23) + 3 * (A * K) * q * x ^ 23 := by ring
      rw [eq]
      have small : x ^ 6 ≤ q * x ^ 23 := by
        have h := enough.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx (by decide : 9 ≤ 17)) pq.le)
        linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ 6)]
      gcongr <;> norm_num

theorem retained_windows_on (K M α : ℝ) (pk : 0 < K) (pm : 0 < M) (pa : 0 < α) :
    ∃ J X : ℝ, 0 < J ∧ 1 ≤ X ∧ ∀ {x : ℝ}, X ≤ x → ∀ {q : ℝ}, 0 < q →
    1 ≤ q * x ^ 9 → ∀ {n : ℕ}
      (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)), P.waste ≤ K * q * x ^ 18 →
      ∀ {δ T : ℝ}, 1 / x ^ 4 ≤ δ / 2 → δ ≤ slopeCutoffAngle → 0 < T → T ≤ x ^ 2 →
      ∀ d : TransportDirection, let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s), s ≤ -1 → gridPhase s = 1 → 0 ≤ r →
      ∀ t ∈ Icc s r, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (J * q * x ^ 23) ∧
        ∀ y ∈ Icc 0 (q * x ^ 30), y ∉ Y → ∃ z, F.position t z = y ∧
          ∀ a b, z ∈ Icc a b → b - a ≤ T →
            Retained tile d F r M (1 / x ^ 6) α (1 / x ^ 3) a b := by
  obtain ⟨A, C, pA, pC, keep⟩ := long_selection
  refine ⟨(8 + 40 * M) * (A * K) + 2 * (20 * M + 1), max 1 (flatCoeff C M / (α * M ^ 2)),
    by positivity, le_max_left .., ?_⟩
  intro x large q pq big n P cost δ T hh hs pt up d tile v s r F start step end' t ht
  obtain ⟨hx, h⟩ := max_le_iff.mp large
  have px : 0 < x := by linarith
  have hp : 0 < δ := by linarith [show 0 < 1 / x ^ 4 by positivity]
  let S := (20 * M + 1) * x ^ 6
  have ts : T ≤ S := up.trans ((pow_le_pow_right₀ hx (by decide : 2 ≤ 6)).trans
    (le_mul_of_one_le_left (by positivity) (by linarith)))
  have room : 2 * (10 * M / (1 / x ^ 6)) + x ≤ S := by
    unfold S
    rw [one_div, div_inv_eq_mul]
    linarith only [le_self_pow₀ hx (by decide : 6 ≠ 0)]
  have err := (long_error pC pm hx).trans ((div_le_iff₀ px).mpr
    (((div_le_iff₀ (by positivity : 0 < α * M ^ 2)).mp h).trans_eq (mul_comm ..)))
  obtain ⟨Y, bound, data⟩ := keep P (by positivity) hp hs d F start step end' pm
    (by positivity : 0 < 1 / x ^ 6) px (by positivity) hh pt ts
    (by positivity : 0 < 1 / x ^ 3) room err t ht
  exact ⟨Y, bound.trans (ENNReal.ofReal_le_ofReal (long_width pA pm pk hx up pq big
    (P.waste_nonneg (by positivity) (by positivity)) cost)), data⟩

theorem retained_windows (K M α : ℝ) (pk : 0 < K) (pm : 0 < M) (pa : 0 < α) :
    ∃ J X : ℝ, 0 < J ∧ 1 ≤ X ∧ ∀ {x : ℝ}, X ≤ x → ∀ {n : ℕ}
      (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ K * x ^ 18 →
      ∀ {δ T : ℝ}, 1 / x ^ 4 ≤ δ / 2 → δ ≤ slopeCutoffAngle → 0 < T → T ≤ x ^ 2 →
      ∀ d : TransportDirection, let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s), s ≤ -1 → gridPhase s = 1 → 0 ≤ r →
      ∀ t ∈ Icc s r, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (J * x ^ 23) ∧
        ∀ y ∈ Icc 0 (x ^ 30), y ∉ Y → ∃ z, F.position t z = y ∧
          ∀ a b, z ∈ Icc a b → b - a ≤ T →
            Retained tile d F r M (1 / x ^ 6) α (1 / x ^ 3) a b := by
  obtain ⟨J,X,pj,hx,get⟩ := retained_windows_on K M α pk pm pa
  refine ⟨J,X,pj,hx,?_⟩
  intro x big
  have h := @get x big 1 one_pos (by rw [one_mul]; exact one_le_pow₀ (hx.trans big))
  rw [one_mul (x ^ 30)] at h
  simp only [one_mul,mul_one] at h
  exact @h

end SquarePacking.WastedSpace.SharpWaste
