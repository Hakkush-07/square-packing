module

public import SquarePacking.Covering.Sparse.Bounded
public import SquarePacking.Covering.Cuts

/-! # Localization on central integer lines

Use the actual atoms on the cuts. Charging a bounded error for the
intersection would conceal the entire saving on an integer board.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Sparse

def central (k x : ℝ) : Prop := k / 4 ≤ x ∧ x ≤ 3 * k / 4 ∧ ∃ i : ℕ, x = i

def ends (k R y : ℝ) : Prop := y ≤ 2 * R ∨ k - 2 * R ≤ y

/-- Parts of the middle grid lines near the two transverse walls. -/
def boundary (k R : ℝ) : Set Point :=
  {z ∈ board k | (central k z.1 ∧ ends k R z.2) ∨ (central k z.2 ∧ ends k R z.1)}

def radius (P : ℝ) := 512 * P ^ 94

def vertical (k i : ℕ) : Set Point := Icc (i : ℝ) i ×ˢ Ioo 0 (k : ℝ)
def horizontal (k j : ℕ) : Set Point := Ioo 0 (k : ℝ) ×ˢ Icc (j : ℝ) j

/-- Analytic input from averaging the two line masses, stopping at
depth P^94. Each selected line costs at most its weighted average. -/
def LineEstimates (A : ℝ) : Prop :=
  ∀ (N k : ℕ) (P D : ℝ) (μ : Measure Point), IsFiniteMeasure μ → k ≤ N → 2 ≤ P →
    8 * radius P ≤ k → Covers k (withUpright (angles N)) μ → μ.real (board k) ≤ (k : ℝ) ^ 2 →
    1 ≤ D → InteriorBound 0 k 0 k D μ →
    ∃ (i j n : ℕ) (p : ℕ → Fin 44 → ℝ) (ν : ℕ → Fin 44 → Measure ℝ),
      0 < i ∧ i < k ∧ 0 < j ∧ j < k ∧
      (∀ a < n, ∀ b, P * 2 ^ a ≤ p a b) ∧
      (∀ a < n, ∀ b, p a b ^ 94 ≤ k ∧ Band (sines N) A D (p a b) (ν a b)) ∧
      μ.real (vertical k i) + μ.real (horizontal k j) ≤
        A * μ.real (boundary k (radius P)) / k +
          2 * ∑ a ∈ Finset.range n, ∑ b, (ν a b).real (closedArc 0 0)

variable {N k : ℕ} {μ : Measure Point} [IsFiniteMeasure μ] {A P : ℝ}

private theorem at_lines (cov : Covers k (withUpright (angles N)) μ)
    {i j : ℕ} (hi : 0 < i) (ik : i < k) (hj : 0 < j) (jk : j < k) :
    (k : ℝ) ^ 2 - μ.real (board k) ≤ 2 * (μ.real (vertical k i) + μ.real (horizontal k j)) := by
  have split {u : ℕ} (hu : 0 < u) (uk : u < k) : Cut.Split 0 k u (k - u) := by
    have pos : (0 : ℝ) < u := by exact_mod_cast hu
    have lt : (u : ℝ) < k := by exact_mod_cast uk
    refine ⟨by linarith, ?_, ?_⟩ <;> rw [Nat.cast_sub uk.le] <;> linarith
  have tests : TestsOn (box 0 k 0 k) (withUpright (angles N)) μ :=
    fun t fit angle => cov t ⟨fit, angle⟩
  have cut := Cut.four_corners tests (.inl rfl) (split hi ik) (split hj jk)
  rw [Nat.cast_sub ik.le, Nat.cast_sub jk.le, add_sub_cancel, add_sub_cancel,
    sub_sub_cancel, sub_sub_cancel, zero_add, zero_add] at cut
  have sub : Icc (j : ℝ) j ⊆ Ioo 0 (k : ℝ) :=
    Icc_subset_Ioo (by exact_mod_cast hj) (by exact_mod_cast jk)
  have le := measureReal_mono (μ := μ) (prod_mono (Subset.rfl : Icc (i : ℝ) i ⊆ _) sub)
  unfold horizontal vertical board
  unfold box at cut
  linarith only [cut, le, show 0 ≤ μ.real (Ioo 0 (k : ℝ) ×ˢ Icc (j : ℝ) j) from measureReal_nonneg]

def tailConstant (A : ℝ) := 4 * (2 * 44 * (395010 * A ^ 2 * (1 + ceiling A)))

/-- At radius 512 P^94 the error is O(P⁻²), hence O(R^(-1/47)). -/
theorem localization (ha : 1 ≤ A) (est : Estimates A) (lines : LineEstimates A)
    (kn : k ≤ N) (hp : 2 ≤ P) (large : 8 * radius P ≤ k)
    (cov : Covers k (withUpright (angles N)) μ) (light : μ.real (board k) ≤ (k : ℝ) ^ 2) :
    (k : ℝ) ^ 2 - μ.real (board k) ≤ tailConstant A / P ^ 2 +
      2 * A * μ.real (boundary k (radius P)) / k := by
  let D := 1 + ceiling A
  have hd : 1 ≤ D := by unfold D; linarith [ceiling_ge_one ha]
  have nk : (k : ℝ) ≤ N := by exact_mod_cast kn
  have sub : InteriorBound 0 k 0 k D μ := by
    have tests : TestsOn (box 0 k 0 k) (withUpright (angles N)) μ :=
      fun t fit angle => cov t ⟨fit, angle⟩
    have l : μ.real (box 0 k 0 k) ≤ (k - 0 : ℝ) * (k - 0 : ℝ) := by
      simpa only [box, board, sq, sub_zero] using light
    intro x X y Y r hr left right bot top xx yy
    simp only [sub_zero, max_self, D, add_sub_cancel_left]
    exact (interior_excess tests l hr (by simp) (by simp) nk left right bot top xx yy).trans
      (mul_le_mul_of_nonneg_left (worst_le ha est N) (by positivity))
  obtain ⟨i, j, n, p, ν, hi, ik, hj, jk, size, bands, avg⟩ :=
    lines N k P D μ inferInstance kn hp large cov light hd sub
  have lower (a) (had : a < n) (b) : 2 ≤ p a b :=
    hp.trans ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (size a had b))
  have sum := sum_discrepancies (R := P ^ 2) (B := 395010 * A ^ 2 * D)
    (by nlinarith) (by positivity) n (fun a b => p a b ^ 2) ν
    (fun a had b => by
      have lo := pow_le_pow_left₀ (by positivity) (size a had b) 2
      rw [mul_pow] at lo
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _)) lo)
    (fun a had b _ => (bands a had b).2.bound ha hd (lower a had b)
      ((bands a had b).1.trans nk))
  have arcs : (∑ a ∈ Finset.range n, ∑ b, (ν a b).real (closedArc 0 0)) ≤
      ∑ a ∈ Finset.range n, ∑ b, discrepancy (ν a b) := by
    refine Finset.sum_le_sum fun a had => Finset.sum_le_sum fun b _ => ?_
    have := (bands a (Finset.mem_range.mp had) b).2.1
    simpa using closedArc_le (ν a b) (le_refl (0 : ℝ))
  push_cast at sum
  unfold tailConstant
  unfold D at sum
  simp only [div_eq_mul_inv] at avg sum ⊢
  linarith only [at_lines cov hi ik hj jk, avg, arcs, sum]

/-- Fixed positive savings force line mass growing at least linearly in k. -/
theorem persistent (ha : 1 ≤ A) (est : Estimates A) (lines : LineEstimates A)
    {d : ℝ} (hd : 0 < d) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ N k : ℕ, k ≤ N → 8 * R ≤ k →
      ∀ μ : Measure Point, IsFiniteMeasure μ → Covers k (withUpright (angles N)) μ →
      d ≤ (k : ℝ) ^ 2 - μ.real (board k) → c * k ≤ μ.real (boundary k R) := by
  let P := max 2 (2 * tailConstant A / d)
  have hp : 2 ≤ P := le_max_left _ _
  have tail : tailConstant A / P ^ 2 ≤ d / 2 := by
    have step : 2 * tailConstant A / d ≤ P ^ 2 :=
      (le_max_right _ _).trans (show P ≤ P ^ 2 by nlinarith)
    rw [div_le_iff₀ hd] at step
    rw [div_le_iff₀ (by positivity)]
    linarith
  have rp : 0 < radius P := by unfold radius; positivity
  refine ⟨radius P, d / (4 * A), rp, by positivity, ?_⟩
  intro N k kn big μ fin cov loss
  have kp : (0 : ℝ) < k := by linarith
  have h := localization ha est lines kn hp big cov (by linarith)
  have le : d / 2 ≤ 2 * A * μ.real (boundary k (radius P)) / k := by linarith
  rw [le_div_iff₀ kp] at le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [le]

end SquarePacking.Covering.Sparse
