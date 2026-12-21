module

public import SquarePacking.WastedSpace.TiltScales.Tails.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Reusing the signed staircase angle at a halved exponent -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Real

def auxiliary (x : ℝ) := arccos (1 - tan x)

def turn (x : ℝ) := if 0 ≤ x then -auxiliary x else auxiliary (-x)

private theorem bounds {x : ℝ} (xp : 0 < x) (xu : x ≤ 1 / 2) :
    √x ≤ auxiliary x ∧ auxiliary x ≤ 4 * √x := by
  have lo := le_tan xp.le (by linarith [pi_gt_three])
  have cp : 1 / 2 ≤ cos x := by nlinarith [one_sub_sq_div_two_le_cos (x := x)]
  have hi : tan x ≤ 2 * x := by
    rw [tan_eq_sin_div_cos,div_le_iff₀ (by linarith : 0 < cos x)]
    nlinarith [sin_le xp.le]
  have eq : cos (auxiliary x) = 1 - tan x := cos_arccos (by linarith) (by linarith)
  have p : 0 ≤ auxiliary x := arccos_nonneg _
  have q : auxiliary x ≤ π / 2 := arccos_le_pi_div_two.mpr (by linarith)
  have u : auxiliary x / 2 ≤ sin (auxiliary x) := by
    have a : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    linarith [mul_le_sin p q, mul_le_mul_of_nonneg_right a p]
  have v : sin (auxiliary x) ^ 2 ≤ 4 * x := by
    have w := sin_sq_add_cos_sq (auxiliary x)
    rw [eq] at w
    nlinarith [sq_nonneg (tan x)]
  constructor
  · apply (sqrt_le_iff.mpr ⟨p,?_⟩)
    linarith [one_sub_sq_div_two_le_cos (x := auxiliary x)]
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, sq_sqrt xp.le]
    linarith [pow_le_pow_left₀ (by positivity) u 2]

private theorem turn_bounds {x : ℝ} (xp : 0 < |x|) (xu : |x| ≤ 1 / 2) :
    √|x| ≤ |turn x| ∧ |turn x| ≤ 4 * √|x| := by
  have a : |turn x| = auxiliary |x| := by
    unfold turn auxiliary
    split
    next h => rw [abs_neg, abs_of_nonneg h, abs_of_nonneg (arccos_nonneg _)]
    next h => rw [abs_of_neg (not_le.mp h), abs_of_nonneg (arccos_nonneg _)]
  rw [a]
  exact bounds xp xu

/-- At each level use one signed angle. When its double is present,
the sign flips and the magnitude is prescribed by the previous band. -/
def Assignment (S : Finset ℝ) (L K root : ℝ) (f : ℝ → ℝ) :=
  ∀ b ∈ S, (threshold L b ≤ |f b| ∧ |f b| ≤ K * threshold L b) ∧
    (b = 2 / 5 → f b = root) ∧ (2 * b ∈ S → f b = turn (f (2 * b)))

theorem assign {S : Finset ℝ} (valid : Valid S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ L in atTop, ∀ root : ℝ,
      threshold L (2 / 5) ≤ |root| → |root| ≤ 4 * threshold L (2 / 5) →
      ∃ f, Assignment S L K root f := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨1,le_rfl,Eventually.of_forall fun _ _ _ _ => ⟨0,by simp [Assignment]⟩⟩
  | insert b S lt ih =>
    obtain ⟨bp,bu⟩ := valid b (Finset.mem_insert_self ..)
    have vs : Valid S := fun _ h => valid _ (Finset.mem_insert_of_mem h)
    obtain ⟨K,hK,old⟩ := ih vs
    have tiny : ∀ᶠ L in atTop, K * threshold L (2 * b) < 1 / 2 := by
      have h := (small (show 0 < 2 * b by positivity)).const_mul K
      exact h.eventually (gt_mem_nhds (by simp))
    refine ⟨4 * K,by linarith,?_⟩
    filter_upwards [old, tiny, eventually_gt_atTop 0] with L ready ht hl
    intro root lo hi
    obtain ⟨f,hf⟩ := ready root lo hi
    let z := if 2 * b ∈ S then turn (f (2 * b))
      else if b = 2 / 5 then root else -(threshold L b)
    let g := Function.update f b z
    have keep (a) (ha : b < a) : g a = f a := Function.update_of_ne ha.ne' ..
    refine ⟨g,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [show g a = z from Function.update_self .., keep _ (by linarith : a < 2 * a)]
      have dbl : 2 * a ≠ a := by linarith
      simp only [Finset.mem_insert, dbl, false_or]
      unfold z
      split
      next h =>
        obtain ⟨l,u⟩ := (hf _ h).1
        have np : a ≠ 2 / 5 := by linarith [(vs _ h).2]
        obtain ⟨p,q⟩ := turn_bounds ((threshold_pos hl _).trans_le l) (u.trans ht.le)
        have sq : threshold L a = √(threshold L (2 * a)) := by
          simpa using half hl (2 * a)
        refine ⟨⟨sq.le.trans ((sqrt_le_sqrt l).trans p), q.trans ?_⟩,fun e => (np e).elim,
          fun _ => rfl⟩
        rw [sq, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (sqrt_le_iff.mpr ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩)
        rw [mul_pow, sq_sqrt (threshold_pos hl _).le]
        exact u.trans (mul_le_mul_of_nonneg_right (by nlinarith) (threshold_pos hl _).le)
      next h =>
        have le : 4 ≤ 4 * K := by linarith
        split
        next e =>
          subst a
          exact ⟨⟨lo,hi.trans (mul_le_mul_of_nonneg_right le (threshold_pos hl _).le)⟩,
            fun _ => rfl, fun hh => (h hh).elim⟩
        next e =>
          rw [abs_neg, abs_of_pos (threshold_pos hl _)]
          exact ⟨⟨le_rfl,le_mul_of_one_le_left (threshold_pos hl _).le (by linarith)⟩,
            fun hh => (e hh).elim, fun hh => (h hh).elim⟩
    · obtain ⟨⟨l,u⟩,eq,step⟩ := hf _ ha
      have ab := lt _ ha
      rw [keep _ ab, keep _ (by linarith : b < 2 * a)]
      refine ⟨⟨l,u.trans (mul_le_mul_of_nonneg_right (by linarith) (threshold_pos hl _).le)⟩,
        eq, fun h => step ?_⟩
      exact (Finset.mem_insert.mp h).resolve_left (by linarith)

end SquarePacking.WastedSpace.Tails
