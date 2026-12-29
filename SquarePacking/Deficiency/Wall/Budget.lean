module

public import SquarePacking.Deficiency.Wall.Product
import SquarePacking.Deficiency.Coefficients.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Four walls sharing one area budget

One wall costs at most one. At the threshold all four walls must
saturate that bound, which fixes each of their three scalar costs.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Wall

variable {L B H Y : ℝ}

/-- The earlier allocation lemma applies after scaling the three costs. -/
theorem product_upper (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (cost : 2 * L + 2 * B + H ≤ 1) :
    (L * B) ^ 3 * H ^ 2 ≤ 3 ^ 6 / 2 ^ 28 := by
  have upper := Coefficients.budget (L := 8 * L) (B := 8 * B) (H := 4 * H)
    (by positivity) (by positivity) (by positivity) (by linarith)
  linarith only [upper]

private theorem unit_equality (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (cost : 2 * L + 2 * B + H ≤ 1) (reach : 3 ^ 6 / 2 ^ 28 ≤ (L * B) ^ 3 * H ^ 2) :
    L = 3 / 16 ∧ B = 3 / 16 ∧ H = 1 / 4 := by
  have rem : 0 ≤ 1 - H := by linarith
  have pair : L * B ≤ (1 - H) ^ 2 / 16 := by
    have sum := pow_le_pow_left₀ (add_nonneg hl hb)
      (show L + B ≤ (1 - H) / 2 by linarith) 2
    linarith only [sum, sq_nonneg (L - B)]
  have high : 27 / 256 ≤ H * (1 - H) ^ 3 := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [reach.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hl hb) pair 3) (sq_nonneg H))]
  have eh : H = 1 / 4 := by
    by_contra ne
    have strict := mul_pos (sq_pos_of_ne_zero (show 4 * H - 1 ≠ 0 by
      intro eq; apply ne; linarith)) (by positivity : 0 < (4 * H - 5) ^ 2 + 2)
    linarith only [strict, high]
  rw [eh] at reach cost
  have prod : 9 / 256 ≤ L * B := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg hl hb) (by decide : (3 : ℕ) ≠ 0)).mp
    linarith only [reach]
  have sum := pow_le_pow_left₀ (add_nonneg hl hb) (show L + B ≤ 3 / 8 by linarith) 2
  have same : (L - B) ^ 2 = 0 := by linarith only [sum, prod, sq_nonneg (L - B)]
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp same)
  subst B
  have low : 3 / 16 ≤ L := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hl (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [prod]
  exact ⟨by linarith, by linarith, eh⟩

variable {l b h : Fin 4 → ℝ}

/-- The costs are fixed before varying the cap scale at any wall. -/
structure Budgets (Y : ℝ) (l b h : Fin 4 → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ l s ∧ 0 ≤ b s ∧ 0 ≤ h s
  total : ∑ s, (2 * l s + 2 * b s + h s) ≤ 4
  tests : ∀ s, Tests (l s) (b s) (h s) Y

/-- Compare the two products on a wall of cost at most one. -/
theorem Budgets.bound (w : Budgets Y l b h) (hy : 0 < Y) :
    2 ^ 17 * Y ^ 3 ≤ 3 ^ 6 / 2 ^ 28 := by
  have sum : ∑ s, (2 * l s + 2 * b s + h s) ≤ ∑ _s : Fin 4, (1 : ℝ) := by
    simpa using w.total
  obtain ⟨s, _, cheap⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty sum
  obtain ⟨hl, hb, hh⟩ := w.nonneg s
  exact (product_lower hl hb hy (w.tests s)).trans (product_upper hl hb hh cheap)

/-- The symmetric allocation realizes every scale allowed by the bound. -/
theorem symmetric (hy : 0 < Y) (bound : 2 ^ 17 * Y ^ 3 ≤ 3 ^ 6 / 2 ^ 28) :
    Budgets Y (fun _ => 3 / 16) (fun _ => 3 / 16) (fun _ => 1 / 4) := by
  refine ⟨fun _ => by norm_num, by norm_num, fun _ => ?_⟩
  exact (tests_iff_product (by norm_num) (by norm_num) (by norm_num) hy).mpr
    (bound.trans_eq (by norm_num))

theorem Budgets.equality (w : Budgets Y l b h) (hy : 0 < Y)
    (tight : 2 ^ 17 * Y ^ 3 = 3 ^ 6 / 2 ^ 28) (s : Fin 4) :
    l s = 3 / 16 ∧ b s = 3 / 16 ∧ h s = 1 / 4 := by
  have pin (i : Fin 4) (hi : 2 * l i + 2 * b i + h i ≤ 1) := by
    obtain ⟨hl, hb, hh⟩ := w.nonneg i
    exact unit_equality hl hb hh hi (tight.ge.trans (product_lower hl hb hy (w.tests i)))
  have low (i : Fin 4) (_ : i ∈ Finset.univ) : 1 ≤ 2 * l i + 2 * b i + h i := by
    by_contra! lt
    obtain ⟨el, eb, eh⟩ := pin i lt.le
    linarith
  have upper : ∑ i, (2 * l i + 2 * b i + h i) ≤ ∑ _i : Fin 4, (1 : ℝ) := by
    simpa using w.total
  have all := (Finset.sum_eq_sum_iff_of_le low).mp
    (le_antisymm (Finset.sum_le_sum low) upper)
  exact pin s (all s (Finset.mem_univ s)).ge

end SquarePacking.Deficiency.Wall
