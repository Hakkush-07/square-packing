module

public import SquarePacking.Covering.Sparse.Angles

/-! # Two scales for sparse tests

Write the depth r as p^94. The tests chosen at the first scale
control the two nonnegative parts of the derivative. At the second
scale this gives a summable bound for the original weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Sparse

def OnSines (S : Finset ℝ) (ν : Measure ℝ) (E : ℝ) : Prop :=
  ∀ s ∈ S, TiltedTest ν E s

def Coarse (S : Finset ℝ) (A D p : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.real univ ≤ A * p ^ 94 ∧ OnSines S ν (A * D)

def Band (S : Finset ℝ) (A D p : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.real univ ≤ A * p ^ 94 ∧
  ∃ ν₁ ν₂, Coarse S A D p ν₁ ∧ Coarse S A D p ν₂ ∧
    OnSines S ν (A * (D + discrepancy ν₁ + discrepancy ν₂) / p ^ 94)

variable {A D p E : ℝ} {ν : Measure ℝ} {N : ℕ}

/-- At a listed scale indexed by j, use only its nineteen magnitudes. -/
theorem OnSines.estimate [IsFiniteMeasure ν] (tests : OnSines (sines N) ν E)
    (he : 0 ≤ E) {j : ℕ} (hj : j ∈ levels N) {V B : ℝ}
    (hv : 0 < V) (le : V ≤ size j) (hi : (radix j : ℝ) * size j ≤ 4 * B) :
    discrepancy ν ≤ 514 * ν.real univ / V ^ 2 + 256 * B * E := by
  have pos := size_pos j
  have big := (mem_levels.mp hj).1
  have fine' : 1 / (1 / size j) ≤ (radix j : ℝ) ^ 16 := by simpa using fine j
  have step := oscillation (ν := ν) he (by positivity : 0 < 1 / size j)
    (by gcongr) (radix_pos j) fine'
    (fun s hs => tests s (Finset.mem_biUnion.mpr ⟨j, hj, hs⟩))
  refine step.trans (add_le_add ?_ ?_)
  · rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    gcongr
  · rw [one_div, div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hi he]

theorem Coarse.bound (h : Coarse (sines N) A D p ν) (ha : 1 ≤ A)
    (hd : 1 ≤ D) (hp : 2 ≤ p) (fits : p ^ 94 ≤ N) :
    discrepancy ν ≤ 770 * A * D * p ^ 37 := by
  obtain ⟨fin, mass, tests⟩ := h
  obtain ⟨j, hj, lo, hi⟩ := choose (a := 2) (b := 3) hp fits (by decide) (by decide) (by decide)
  have first : p ^ 32 ≤ size j := lo
  have last : (radix j : ℝ) * size j ≤ 4 * p ^ 37 := hi
  have pp : 0 < p := by linarith
  have ap : 0 < A := by linarith
  have dp : 0 < D := by linarith
  calc
    _ ≤ 514 * ν.real univ / (p ^ 32) ^ 2 + 256 * p ^ 37 * (A * D) :=
      tests.estimate (by positivity) hj (by positivity) first last
    _ ≤ 514 * (A * p ^ 94) / (p ^ 32) ^ 2 + 256 * p ^ 37 * (A * D) := by gcongr
    _ = 514 * A * p ^ 30 + 256 * p ^ 37 * (A * D) := by field_simp
    _ ≤ 514 * A * D * p ^ 37 + 256 * p ^ 37 * (A * D) := by
      apply add_le_add_left
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) hd)
        (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity) (by positivity)
    _ = _ := by ring

theorem Band.bound (h : Band (sines N) A D p ν) (ha : 1 ≤ A)
    (hd : 1 ≤ D) (hp : 2 ≤ p) (fits : p ^ 94 ≤ N) :
    discrepancy ν ≤ 395010 * A ^ 2 * D / p ^ 2 := by
  obtain ⟨fin, mass, ν₁, ν₂, h₁, h₂, tests⟩ := h
  have := h₁.1
  have := h₂.1
  obtain ⟨j, hj, lo, hi⟩ := choose (a := 3) (b := 4) hp fits (by decide) (by decide) (by decide)
  have first : p ^ 48 ≤ size j := lo
  have last : (radix j : ℝ) * size j ≤ 4 * p ^ 55 := hi
  have pp : 0 < p := by linarith
  have ap : 0 < A := by linarith
  have dp : 0 < D := by linarith
  have p37 : 1 ≤ p ^ 37 := one_le_pow₀ (by linarith)
  have sum : D + discrepancy ν₁ + discrepancy ν₂ ≤ 1541 * A * D * p ^ 37 := by
    have le := le_mul_of_one_le_right dp.le (one_le_mul_of_one_le_of_one_le ha p37)
    linarith only [le, h₁.bound ha hd hp fits, h₂.bound ha hd hp fits]
  have nn := discrepancy_nonneg ν₁
  have nn' := discrepancy_nonneg ν₂
  refine (tests.estimate (by positivity) hj (by positivity) first last).trans ?_
  calc
    _ ≤ 514 * (A * p ^ 94) / (p ^ 48) ^ 2 +
        256 * p ^ 55 * (A * (1541 * A * D * p ^ 37) / p ^ 94) := by gcongr
    _ = 514 * A / p ^ 2 + 394496 * A ^ 2 * D / p ^ 2 := by field_simp; ring
    _ ≤ 514 * (A ^ 2 * D) / p ^ 2 + 394496 * A ^ 2 * D / p ^ 2 := by
      have ad : A ≤ A ^ 2 * D := by
        linarith only [le_mul_of_one_le_right ap.le (one_le_mul_of_one_le_of_one_le ha hd)]
      gcongr
    _ = _ := by ring

end SquarePacking.Covering.Sparse
