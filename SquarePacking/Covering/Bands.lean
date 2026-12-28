module

public import SquarePacking.Covering.Period

/-! # Two successive estimates for a weighted band

Write r = p^9. The first estimate is used on two nonnegative weights
whose difference is the derivative of the tangential cutoff. The second
keeps this signed first moment and gains a summable factor 1/p.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering

/-- The two parts of the derivative obey the coarse chord bound. -/
def Coarse (A D p : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.real univ ≤ A * p ^ 9 ∧ TiltedTests ν (A * D)

/-- The mass and integrated chord estimates needed from the weighted tile tests.
D is one plus the worst saving at the current horizon. -/
def Band (A D p : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.real univ ≤ A * p ^ 9 ∧
  ∃ ν₁ ν₂, Coarse A D p ν₁ ∧ Coarse A D p ν₂ ∧
    TiltedTests ν (A * (D + discrepancy ν₁ + discrepancy ν₂) / p ^ 9)

variable {A D p : ℝ} {ν : Measure ℝ}

theorem Coarse.bound (h : Coarse A D p ν) (ha : 1 ≤ A) (hd : 1 ≤ D) (hp : 2 ≤ p) :
    discrepancy ν ≤ 27 * A * D * p ^ 3 := by
  obtain ⟨fin, mass, step⟩ := h
  have p3 : 4 ≤ p ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 3]
  have small : 1 / p ^ 3 ≤ 1 / 4 := by gcongr
  apply ((step.steps (by positivity)).bound (by positivity) (by positivity) small).trans
  calc
    _ ≤ 16 * (A * p ^ 9) * (1 / p ^ 3) ^ 2 + 11 * (A * D) / (1 / p ^ 3) := by gcongr
    _ = (16 * A + 11 * A * D) * p ^ 3 := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith

theorem Band.bound (h : Band A D p ν) (ha : 1 ≤ A) (hd : 1 ≤ D) (hp : 2 ≤ p) :
    discrepancy ν ≤ 621 * A ^ 2 * D / p := by
  obtain ⟨fin, mass, ν₁, ν₂, h₁, h₂, step⟩ := h
  have := h₁.1
  have := h₂.1
  have pos : 0 < p := by linarith
  have p3 : 1 ≤ p ^ 3 := one_le_pow₀ (by linarith)
  have p5 : 4 ≤ p ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 5]
  have small : 1 / p ^ 5 ≤ 1 / 4 := by gcongr
  have sum : D + discrepancy ν₁ + discrepancy ν₂ ≤ 55 * A * D * p ^ 3 := by
    have le := le_mul_of_one_le_right (show 0 ≤ D by linarith)
      (one_le_mul_of_one_le_of_one_le ha p3)
    linarith only [le, h₁.bound ha hd hp, h₂.bound ha hd hp]
  have nn := discrepancy_nonneg ν₁
  have nn' := discrepancy_nonneg ν₂
  refine ((step.steps (by positivity)).bound (by positivity) (by positivity) small).trans ?_
  calc
    _ ≤ 16 * (A * p ^ 9) * (1 / p ^ 5) ^ 2 +
        11 * (A * (55 * A * D * p ^ 3) / p ^ 9) / (1 / p ^ 5) := by gcongr
    _ = (16 * A + 605 * A ^ 2 * D) / p := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ pos.le
      nlinarith only [le_mul_of_one_le_right (show 0 ≤ A by linarith)
        (one_le_mul_of_one_le_of_one_le ha hd)]

private theorem geometric (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / (2 : ℝ) ^ i) = 2 - 2 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- Sum any fixed number of discrepancies per doubling of the scale. -/
theorem sum_discrepancies {R B : ℝ} (hr : 2 ≤ R) (hb : 0 ≤ B) (n : ℕ) {w : ℕ}
    (scale : ℕ → Fin w → ℝ) (measures : ℕ → Fin w → Measure ℝ)
    (size : ∀ i < n, ∀ j, R * 2 ^ i ≤ scale i j)
    (est : ∀ i < n, ∀ j, 2 ≤ scale i j → discrepancy (measures i j) ≤ B / scale i j) :
    ∑ i ∈ Finset.range n, ∑ j, discrepancy (measures i j) ≤ 2 * w * B / R := by
  have rp : 0 < R := by linarith
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∑ _j : Fin w, B / (R * 2 ^ i) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
      have lo := size i (Finset.mem_range.mp hi) j
      have ge := le_mul_of_one_le_right rp.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i))
      apply (est i (Finset.mem_range.mp hi) j (hr.trans (ge.trans lo))).trans
      exact div_le_div_of_nonneg_left hb (by positivity) lo
    _ = (w * B / R) * ∑ i ∈ Finset.range n, (1 / (2 : ℝ) ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [geometric]
      apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
      exact le_of_eq (by ring)

/-- Four bands per scale suffice for the two cuts and the two ends.
The scales are read from the smallest upwards. -/
theorem sum_bands {R : ℝ} (ha : 1 ≤ A) (hd : 1 ≤ D) (hr : 2 ≤ R) (n : ℕ)
    (scale : ℕ → Fin 4 → ℝ) (measures : ℕ → Fin 4 → Measure ℝ)
    (size : ∀ i < n, ∀ j, R * 2 ^ i ≤ scale i j)
    (test : ∀ i < n, ∀ j, Band A D (scale i j) (measures i j)) :
    ∑ i ∈ Finset.range n, ∑ j, discrepancy (measures i j) ≤ 4968 * A ^ 2 * D / R := by
  have le := sum_discrepancies (B := 621 * A ^ 2 * D) hr (by positivity) n scale measures size
    (fun i hi j => (test i hi j).bound ha hd)
  exact le.trans_eq (by norm_num; ring)

end SquarePacking.Covering
