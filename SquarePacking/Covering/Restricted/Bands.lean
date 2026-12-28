module

public import SquarePacking.Covering.Bounded

/-! # Testing only sines up to 1/q

Write the depth as q²p⁹ and K = q² + D. The scale q² in the first
bound pays for shorter connecting steps. In the second bound keep
the two terms separate to recover a better estimate at large depths.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Restricted

def angles (ε : ℝ) : Set Real.Angle := {θ | sine θ ≤ ε}

def Tests (q : ℝ) (ν : Measure ℝ) (E : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / q → TiltedTest ν E s

def Coarse (q A K p : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.real univ ≤ A * q ^ 2 * p ^ 9 ∧ Tests q ν (A * K / q ^ 2)

def Band (q A K p : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.real univ ≤ A * q ^ 2 * p ^ 9 ∧
  ∃ ν₁ ν₂, Coarse q A K p ν₁ ∧ Coarse q A K p ν₂ ∧
    Tests q ν (A * (K + discrepancy ν₁ + discrepancy ν₂) / (q ^ 2 * p ^ 9))

variable {q A K p E : ℝ} {ν : Measure ℝ}

/-- Inverse step scales U and V avoid a case split at u = 1/q². -/
theorem Tests.bound [IsFiniteMeasure ν] (h : Tests q ν E) (he : 0 ≤ E) (hq : 2 ≤ q)
    {U V : ℝ} (small : 2 * q ≤ U) (fit : U ≤ V) (reach : q ^ 2 ≤ V) :
    discrepancy ν ≤ 16 * ν.real univ / U ^ 2 + 11 * E * V := by
  have cap : 1 / q ≤ 1 / 2 := by gcongr
  have qp : 0 < q := by linarith
  have up : 0 < U := by linarith
  have vp : 0 < V := by linarith
  refine csSup_le ⟨_, 0, 0, rfl⟩ ?_
  rintro _ ⟨x, y, rfl⟩
  have steps := fun s hs le => (h s hs le).step he hs (le.trans cap)
  have bound := Phase.restricted (primitive_phase ν) he steps
    (show 2 * (1 / U) ≤ 1 / q by field_simp; linarith) cap
    (show 0 < 1 / V by positivity) (by gcongr) (by rw [div_pow, one_pow]; gcongr) x y
  simpa only [div_eq_mul_inv, one_mul, inv_pow, inv_inv] using bound

theorem Coarse.bound (h : Coarse q A K p ν) (ha : 1 ≤ A) (hq : 2 ≤ q)
    (hk : q ^ 2 ≤ K) (hp : 2 ≤ p) : discrepancy ν ≤ 27 * A * K * p ^ 3 := by
  obtain ⟨fin, mass, tests⟩ := h
  have k1 : 1 ≤ K := by nlinarith
  have q1 : 1 ≤ q := by linarith
  have pp : 0 < p := by linarith
  have p3 : 2 ≤ p ^ 3 := hp.trans (le_self_pow₀ (by linarith) (by decide))
  have ub : 2 * q ≤ q * p ^ 3 := by rw [mul_comm]; gcongr
  have vb : q * p ^ 3 ≤ q ^ 2 * p ^ 3 := by gcongr; nlinarith
  have reach : q ^ 2 ≤ q ^ 2 * p ^ 3 := le_mul_of_one_le_right (by positivity) (by linarith)
  refine (tests.bound (by positivity) hq ub vb reach).trans ?_
  calc
    _ ≤ 16 * (A * q ^ 2 * p ^ 9) / (q * p ^ 3) ^ 2 +
        11 * (A * K / q ^ 2) * (q ^ 2 * p ^ 3) := by gcongr
    _ = (16 * A + 11 * A * K) * p ^ 3 := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith

theorem Band.refined (h : Band q A K p ν) (ha : 1 ≤ A) (hq : 2 ≤ q)
    (hk : q ^ 2 ≤ K) (hp : 2 ≤ p) :
    discrepancy ν ≤ 621 * A ^ 2 * K / (q * p) + 605 * A ^ 2 * K / p ^ 6 := by
  obtain ⟨fin, mass, ν₁, ν₂, h₁, h₂, tests⟩ := h
  have := h₁.1
  have := h₂.1
  have qp : 0 < q := by linarith
  have pp : 0 < p := by linarith
  have k1 : 1 ≤ K := by nlinarith
  have p3 : 1 ≤ p ^ 3 := one_le_pow₀ (by linarith)
  have p5 : 2 ≤ p ^ 5 := hp.trans (le_self_pow₀ (by linarith) (by decide))
  have ub : 2 * q ≤ q * p ^ 5 := by rw [mul_comm]; gcongr
  have vb : q * p ^ 5 ≤ q * p ^ 5 + q ^ 2 := le_add_of_nonneg_right (by positivity)
  have reach : q ^ 2 ≤ q * p ^ 5 + q ^ 2 := le_add_of_nonneg_left (by positivity)
  have sum : K + discrepancy ν₁ + discrepancy ν₂ ≤ 55 * A * K * p ^ 3 := by
    have le := le_mul_of_one_le_right (show 0 ≤ K by linarith)
      (one_le_mul_of_one_le_of_one_le ha p3)
    linarith only [le, h₁.bound ha hq hk hp, h₂.bound ha hq hk hp]
  have nn := discrepancy_nonneg ν₁
  have nn' := discrepancy_nonneg ν₂
  refine (tests.bound (by positivity) hq ub vb reach).trans ?_
  calc
    _ ≤ 16 * (A * q ^ 2 * p ^ 9) / (q * p ^ 5) ^ 2 +
        11 * (A * (55 * A * K * p ^ 3) / (q ^ 2 * p ^ 9)) * (q * p ^ 5 + q ^ 2) := by gcongr
    _ = 16 * A / p + 605 * A ^ 2 * K / (q * p) + 605 * A ^ 2 * K / p ^ 6 := by
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_left
      have le : q ≤ A * K :=
        (show q ≤ K by nlinarith).trans (le_mul_of_one_le_left (by positivity) ha)
      field_simp
      linarith only [le]

private theorem compare (h : Band q A K p ν) (ha : 1 ≤ A) (hq : 2 ≤ q)
    (hk : q ^ 2 ≤ K) (hp : 2 ≤ p) {z : ℝ} (hz : 0 < z) (step : z ≤ q * p) (mass : z ≤ p ^ 6) :
    discrepancy ν ≤ 1226 * A ^ 2 * K / z := by
  have kp : 0 ≤ K := (sq_nonneg q).trans hk
  refine (h.refined ha hq hk hp).trans ?_
  have e : 1226 * A ^ 2 * K / z = 621 * A ^ 2 * K / z + 605 * A ^ 2 * K / z := by ring
  rw [e]
  gcongr

theorem Band.bound (h : Band q A K p ν) (ha : 1 ≤ A) (hq : 2 ≤ q)
    (hk : q ^ 2 ≤ K) (hp : 2 ≤ p) : discrepancy ν ≤ 1226 * A ^ 2 * K / p :=
  compare h ha hq hk hp (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
    (le_self_pow₀ (by linarith) (by decide))

/-- Once p⁵ ≥ q the full discrepancy costs only order q/p for K = O(q²). -/
theorem Band.deep (h : Band q A K p ν) (ha : 1 ≤ A) (hq : 2 ≤ q)
    (hk : q ^ 2 ≤ K) (hp : 2 ≤ p) (large : q ≤ p ^ 5) :
    discrepancy ν ≤ 1226 * A ^ 2 * K / (q * p) :=
  compare h ha hq hk hp (by positivity) le_rfl
    (by rw [show p ^ 6 = p ^ 5 * p by ring]; gcongr)

end SquarePacking.Covering.Restricted
