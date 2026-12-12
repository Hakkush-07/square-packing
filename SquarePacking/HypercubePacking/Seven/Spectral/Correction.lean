module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spectral correction from the unmarked pairs of a column

The positive and negative parts have equal mass. Remove the product of their
two maxima from each directed sum. Any further omissions only decrease the
upper bound, so several columns can use the same set of marked pairs.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.Seven

private theorem directed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {skip : ι → ι → Prop} [DecidableRel skip] {a b : ι} (hab : skip a b) :
    (∑ i, ∑ k, if i = k ∨ skip i k then 0 else p i * q k) ≤
      (∑ i, p i) * (∑ k, q k) - p a * q b := by
  calc
    _ ≤ ∑ i, ∑ k, (p i * q k - (if i = a then p i else 0) * (if k = b then q k else 0)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
      have h := mul_nonneg (hp i) (hq k)
      by_cases hi : i = a
      · subst i
        by_cases hk : k = b
        · subst k
          simp [hab]
        · simp only [ite_eq_right hk, mul_zero, sub_zero]
          split <;> first | exact h | exact le_rfl
      · simp only [ite_eq_right hi, zero_mul, sub_zero]
        split <;> first | exact h | exact le_rfl
    _ = _ := by simp only [sum_sub_distrib, ← mul_sum, ← sum_mul]; simp

private theorem deficit {P A B t : ℝ} (hP : 0 ≤ P) (h : 2 * P ≤ 1)
    (hA : A ≤ P) (hB : B ≤ P) (ht' : t ^ 2 ≤ 2 * (A + B) * P) :
    2 * (P * P - A * B) ≤ 2 * (2 * P - t) := by
  have htP : t ≤ 2 * P := by
    nlinarith only [hP, ht', mul_le_mul_of_nonneg_right (add_le_add hA hB) hP]
  calc
    _ ≤ (2 * P) ^ 2 - t ^ 2 := by
      linarith only [ht', mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
    _ ≤ _ := by
      linarith only [mul_nonneg (sub_nonneg.mpr htP)
        (sub_nonneg.mpr (add_le_add h (htP.trans h)))]

/-- One marked pair per column suffices for the correction. Both directions
must be omitted, but no symmetry is required of the other omissions. -/
theorem column_correction (z : Fin 7 → ℝ) (hz : ∑ i, z i = 0) (hl : ∑ i, |z i| ≤ 1) :
    ∃ m : Fin 7 × Fin 7, ∀ (skip : Fin 7 → Fin 7 → Prop) [DecidableRel skip],
      skip m.1 m.2 → skip m.2 m.1 →
      (∑ i, ∑ k, if i = k ∨ skip i k then (0 : ℝ) else -(z i * z k)) ≤
        2 * ((∑ i, |z i|) - Real.sqrt 2 * Real.sqrt (∑ i, z i ^ 2)) := by
  let p := fun i => (|z i| + z i) / 2
  let q := fun i => (|z i| - z i) / 2
  let P := (∑ i, |z i|) / 2
  have hp (i) : 0 ≤ p i := div_nonneg (by linarith only [neg_le_abs (z i)]) (by norm_num)
  have hq (i) : 0 ≤ q i := div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)
  have sp : ∑ i, p i = P := by simp [p, P, ← sum_div, sum_add_distrib, hz]
  have sq' : ∑ i, q i = P := by simp [q, P, ← sum_div, sum_sub_distrib, hz]
  have mass : 2 * P = ∑ i, |z i| := by dsimp [P]; ring
  have hP : 0 ≤ P := by rw [← sp]; exact sum_nonneg fun i _ => hp i
  obtain ⟨a, _, ha⟩ := exists_max_image univ p univ_nonempty
  obtain ⟨b, _, hb⟩ := exists_max_image univ q univ_nonempty
  have hA : p a ≤ P := sp ▸ single_le_sum (f := p) (fun i _ => hp i) (mem_univ a)
  have hB : q b ≤ P := sq' ▸ single_le_sum (f := q) (fun i _ => hq i) (mem_univ b)
  have hs : ∑ i, z i ^ 2 ≤ (p a + q b) * P := by
    calc
      _ ≤ ∑ i, (p a * p i + q b * q i) := by
        refine sum_le_sum fun i hi => ?_
        have he : z i ^ 2 = p i * p i + q i * q i := by
          dsimp [p, q]
          linarith only [sq_abs (z i)]
        rw [he]
        exact add_le_add (mul_le_mul_of_nonneg_right (ha i hi) (hp i))
          (mul_le_mul_of_nonneg_right (hb i hi) (hq i))
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sp, sq', add_mul]
  refine ⟨(a, b), fun skip _ hab hba => ?_⟩
  have h₁ := directed hp hq hab
  have h₂ := directed hq hp hba
  rw [sp, sq'] at h₁ h₂
  calc
    _ ≤ ∑ i, ∑ k, ((if i = k ∨ skip i k then 0 else p i * q k) +
          (if i = k ∨ skip i k then 0 else q i * p k)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
      split
      · simp
      · have h := neg_le_abs (z i * z k)
        rw [abs_mul] at h
        dsimp [p, q]
        linarith only [h]
    _ ≤ 2 * (P * P - p a * q b) := by
      simp only [sum_add_distrib]
      linarith only [h₁, h₂]
    _ ≤ _ := by
      rw [← mass]
      apply deficit hP (mass.trans_le hl) hA hB
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      linarith only [hs]

end SquarePacking.HypercubePacking.Seven
