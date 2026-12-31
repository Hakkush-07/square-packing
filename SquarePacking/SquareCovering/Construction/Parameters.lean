module

public import SquarePacking.SquareCovering.Construction.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting the tilt from the side and the gap to the next integer -/

@[expose] public section
noncomputable section

namespace SquarePacking.SquareCovering.Construction

/-- An integer scale parameter `a` gives block width of order `a²`,
stack tilt of order `a⁻²` and end tilt of order `a⁻¹`. -/
theorem scale_exists {a : ℕ} (ha : 160 ≤ (a : ℝ)) :
    ∃ s : Scale, s.N = a ^ 2 ∧ s.r * a = 40 := by
  have pa : 0 < (a : ℝ) := by linarith
  let r : ℝ := 40 / a
  have small : r ≤ 1 / 4 := (div_le_iff₀ pa).mpr (by linarith)
  let R := (a : ℝ) ^ 2 + 1 / 2 - r
  have large : 100 ≤ (a : ℝ) ^ 2 := by nlinarith
  have lower : (a : ℝ) ^ 2 ≤ R := by unfold R; linarith only [small]
  have pos : 0 < R := by linarith only [large, lower]
  let z := 1 / R
  have hz : 0 < z := by unfold z; positivity
  have tune : z * R = 1 := div_mul_cancel₀ _ pos.ne'
  have zn : z * (a : ℝ) ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left lower hz.le).trans_eq tune
  have za : z * a ≤ 1 / 2 := by
    have aux : 2 * (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left aux hz.le, zn]
  let q := √(2 * z + z ^ 2)
  have hq : 0 < q := by unfold q; positivity
  have qs : q ^ 2 = 2 * z + z ^ 2 := Real.sq_sqrt (by positivity)
  have qa : q * a ≤ 3 / 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [mul_pow, qs]
    linarith only [zn, pow_le_pow_left₀ (mul_nonneg hz.le pa.le) za 2]
  have margin : 20 * (q + z) ≤ r := (le_div_iff₀ pa).mpr (by linarith only [qa, za])
  refine ⟨⟨a ^ 2, z, √(1 + z ^ 2), q, r, ?_, hz, by positivity, hq, Real.sq_sqrt (by positivity),
    by linarith only [qs], margin, small, ?_⟩, rfl, div_mul_cancel₀ _ pa.ne'⟩
  · push_cast
    exact large
  · push_cast
    exact tune

/-- Balance the stack cost `L / a²`, the linear end cost `a²` and
the repeated end cost `δ a³`. Here `A` is the desired error scale. -/
theorem balanced {L δ A : ℝ} (hp : 0 < A)
    (h₁ : L ≤ A ^ 2) (h₂ : L ^ 3 * δ ^ 2 ≤ A ^ 5)
    {a : ℕ} (ha : 160 ≤ (a : ℝ)) (lo : 8 * A * (a : ℝ) ^ 2 ≤ L)
    (hi : L ≤ 32 * A * (a : ℝ) ^ 2) (deficit : δ = ⌈L⌉₊ - L)
    (gap : 192 * A < 3 * L * δ) :
    excess 3 L ≤ 50000 * A := by
  obtain ⟨s, ns, rs⟩ := scale_exists ha
  have n : (s.N : ℝ) = (a : ℝ) ^ 2 := by rw [ns]; push_cast; rfl
  have hL : 0 ≤ L := le_trans (by positivity) lo
  have hz : L * s.z ≤ 32 * A := by
    have pay := s.zN
    rw [n] at pay
    linarith only [mul_le_mul_of_nonneg_right hi s.hz.le,
      mul_le_mul_of_nonneg_left pay hp.le]
  have dg : 2 * s.z ≤ δ := by
    by_contra! h
    linarith only [gap, hz, mul_le_mul_of_nonneg_left h.le hL]
  have size : 8 * (a : ℝ) ^ 2 ≤ A := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [lo, h₁]
  have large : 50 * (s.N : ℝ) ^ 2 ≤ L := by
    rw [n]
    linarith only [lo, mul_le_mul_of_nonneg_right size (sq_nonneg (a : ℝ)),
      show 0 ≤ (a : ℝ) ^ 4 by positivity]
  have ends : δ * (a : ℝ) ^ 3 ≤ A := by
    have cost : A * (a : ℝ) ^ 2 ≤ L := by
      linarith only [lo, mul_nonneg hp.le (sq_nonneg (a : ℝ))]
    have c := pow_le_pow_left₀ (mul_nonneg hp.le (sq_nonneg (a : ℝ))) cost 3
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hp.le
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    linarith only [h₂, mul_le_mul_of_nonneg_right c (sq_nonneg δ)]
  have bill := s.tilted_bound large deficit dg
  rw [n] at bill
  have price : s.r * δ * ((a : ℝ) ^ 2) ^ 2 = 40 * (δ * (a : ℝ) ^ 3) := by
    rw [← rs]
    ring
  linarith only [bill, price, hz, size, ends, hp.le]

end SquarePacking.SquareCovering.Construction
