module

public import SquarePacking.Covering.Approximation

/-! # No fixed finite list can keep savings bounded

The uniform estimate also applies to a list chosen separately for each
horizon. For a single fixed list there is a stronger polynomial estimate.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Covering

/-- Adjoin the upright orientation without counting it against the list size. -/
def withUpright (Θ : Finset Real.Angle) : Set Real.Angle := insert 0 (Θ : Set Real.Angle)

private theorem witness {d m M : ℕ} {Θ : Finset Real.Angle}
    (hd : 0 < d) (hm : 0 < m) (mb : m ≤ M) (h : ∀ θ ∈ Θ, Matches d m θ) :
    ∃ k : ℕ, 2 * d ≤ k ∧ k ≤ 2 * d * M ∧ (d : ℝ) < saving k (withUpright Θ) := by
  refine ⟨2 * d * m, Nat.le_mul_of_pos_right _ hm, Nat.mul_le_mul_left _ mb,
    line_certificate hd hm ?_⟩
  intro θ hθ
  rcases hθ with rfl | mem
  · exact matches_zero _ _
  · exact h θ mem

theorem finite_list (Θ : Finset Real.Angle) {d : ℕ} (hd : 0 < d) :
    ∃ k : ℕ, 2 * d ≤ k ∧ k ≤ 2 * d * (33 * d ^ 2) ^ (2 ^ Θ.card - 1) ∧
      (d : ℝ) < saving k (withUpright Θ) := by
  obtain ⟨m, hm, mb, h⟩ := uniform_spacing hd Θ
  exact witness hd hm mb h

/-- A common list that works up to N must have at least
(log log N - log log (33 d²)) / log 2 entries, for any positive integer
upper bound d on the savings. -/
theorem list_size_lower (Θ : Finset Real.Angle) {d N : ℕ} (hd : 0 < d) (hN : 1 < N)
    (works : ∀ k : ℕ, 1 ≤ k → k ≤ N → saving k (withUpright Θ) ≤ d) :
    Real.log (Real.log N) <
      Θ.card * Real.log 2 + Real.log (Real.log (33 * (d : ℝ) ^ 2)) := by
  obtain ⟨k, lo, hi, gap⟩ := finite_list Θ hd
  have short : N < k := lt_of_not_ge fun hk => gap.not_ge (works k (by omega) hk)
  have small : 2 * d ≤ 33 * d ^ 2 := by nlinarith
  have bound : N < (33 * d ^ 2) ^ (2 ^ Θ.card) := by
    apply lt_of_lt_of_le short
    apply hi.trans
    nth_rw 2 [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := Θ.card))]
    rw [pow_succ' (33 * d ^ 2)]
    exact Nat.mul_le_mul_right _ small
  have big : 1 < (N : ℝ) := by exact_mod_cast hN
  have br : (N : ℝ) < (33 * (d : ℝ) ^ 2) ^ (2 ^ Θ.card : ℕ) := by exact_mod_cast bound
  have dp : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have bp : 1 < 33 * (d : ℝ) ^ 2 := by nlinarith
  have le := Real.log_lt_log (Real.log_pos big) (Real.log_lt_log (by linarith) br)
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity)
    (Real.log_pos bp).ne', Real.log_pow] at le
  exact le

private theorem scaled_boxes (d : ℕ) (A : Finset Real.Angle) :
    boxes d A ≤ d ^ A.card * boxes 1 A := by
  rw [boxes, boxes, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod
  intro θ _
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  have b : 8 / sine θ ≤ (bins 1 θ : ℝ) := by
    unfold bins
    simpa using Nat.le_ceil (8 / sine θ)
  exact (show 8 * (d : ℝ) / sine θ = d * (8 / sine θ) by ring).le.trans
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg d))

theorem fixed_list_bound (Θ : Finset Real.Angle) :
    ∃ B : ℕ, 0 < B ∧ ∀ d : ℕ, 0 < d →
      ∃ k : ℕ, 2 * d ≤ k ∧ k ≤ B * d ^ (Θ.card + 1) ∧
        (d : ℝ) < saving k (withUpright Θ) := by
  classical
  let A := Θ.filter (fun θ => 0 < sine θ)
  have pos : ∀ θ ∈ A, 0 < sine θ := fun _ h => (mem_filter.mp h).2
  refine ⟨2 * boxes 1 A, Nat.mul_pos (by decide) (boxes_pos Nat.one_pos pos), ?_⟩
  intro d hd
  obtain ⟨m, hm, mb, h⟩ := simultaneous hd pos
  have matchAll : ∀ θ ∈ Θ, Matches d m θ := by
    intro θ hθ
    rcases (show 0 ≤ sine θ from abs_nonneg _).eq_or_lt with zero | hs
    · right
      rw [← zero, mul_zero]
      exact zero_le_one
    exact h _ (mem_filter.mpr ⟨hθ, hs⟩)
  obtain ⟨k, lo, hi, gap⟩ := witness hd hm mb matchAll
  refine ⟨k, lo, hi.trans ?_, gap⟩
  have le : A.card ≤ Θ.card := card_filter_le _ _
  calc
    _ ≤ 2 * d * (d ^ Θ.card * boxes 1 A) := by
      apply Nat.mul_le_mul_left
      exact (scaled_boxes _ _).trans (by gcongr)
    _ = _ := by ring

/-- Along arbitrarily large integer sides, the saving grows at least as
a positive multiple of k raised to the reciprocal of the list size plus one. -/
theorem fixed_list (Θ : Finset Real.Angle) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      c * (k : ℝ) ^ (1 / ((Θ.card : ℝ) + 1)) < saving k (withUpright Θ) := by
  obtain ⟨B, hb, bounds⟩ := fixed_list_bound Θ
  let p := 1 / ((Θ.card : ℝ) + 1)
  refine ⟨((B : ℝ) ^ p)⁻¹, by positivity, ?_⟩
  intro K
  obtain ⟨k, lo, hi, gap⟩ := bounds (K + 1) (by omega)
  refine ⟨k, by omega, lt_of_le_of_lt ?_ gap⟩
  have le : (k : ℝ) ≤ B * (↑(K + 1 : ℕ) : ℝ) ^ (Θ.card + 1) := by exact_mod_cast hi
  have eq : ((Θ.card + 1 : ℕ) : ℝ) * p = 1 := by
    unfold p
    push_cast
    field_simp
  have root := Real.rpow_le_rpow (Nat.cast_nonneg _) le (show 0 ≤ p by unfold p; positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    eq, Real.rpow_one] at root
  exact (inv_mul_le_iff₀ (by positivity : 0 < (B : ℝ) ^ p)).mpr root

end SquarePacking.Covering
