module

public import SquarePacking.WastedSpace.Transition.Holes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of all six errors on the critical scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

variable {k n : ℕ} {r : ℝ}

/-- Beating the grid gives a uniform waste bound on the critical scale. -/
theorem competitive {E M : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (size : k * r ≤ M * E) (extra : k ^ 2 < n) (P : Packing (Fin n) (k + r) (k + r)) :
    P.waste ≤ 3 * M * E := by
  have h : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h' : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast extra.le
  have small : r ≤ k := by linarith
  simp only [Packing.waste, Fintype.card_fin]
  linarith only [h', size, mul_le_mul_of_nonneg_right small hr]

private theorem count_bound {E M : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (size : k * r ≤ M * E) (P : Packing (Fin n) (k + r) (k + r)) :
    n * r ^ 2 ≤ 4 * M ^ 2 * E ^ 2 := by
  have h : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have small : r ≤ k := by linarith
  have a := P.card_le_area (by positivity) (by positivity)
  rw [Fintype.card_fin] at a
  have len : (k + r) * r ≤ 2 * (M * E) := by
    linarith only [size, mul_le_mul_of_nonneg_right small hr]
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg r),
    pow_le_pow_left₀ (by positivity) len 2]

/-- Dimensionless mask requirements. It suffices for the missing mass
and the low energy to be small compared to k. The clearance term is
governed by a square of the radius, independently of the slope. -/
structure Small {k n : ℕ} {r : ℝ} (P : Packing (Fin n) (k + r) (k + r))
    (E σ d t μ R p q : ℝ) (a b : ℝ → ℝ) : Prop where
  slope : d * E ≤ σ
  ratio : r ≤ σ * t
  clear : r * (R + 6) ^ 2 ≤ σ * μ
  mass : (k : ℝ) * (2 - (p + q)) -
    ((∫ y in Icc 0 (k + r), a y) + ∫ x in Icc 0 (k + r), b x) ≤ σ * k
  energy : maskedEnergy P t a b ≤ σ * k

/-- Uniform over packings with bounded scaled shift and waste.
No condition on the total angular energy is required from the caller. -/
theorem errors {M C D : ℝ} (hm : 1 ≤ M) (pc : 0 < C) (pd : 0 < D) :
    ∃ K > (0 : ℝ), ∀ {k n : ℕ} {r E σ d t μ R p q : ℝ} {a b : ℝ → ℝ},
    1 ≤ k → 0 ≤ r → r ≤ 1 / 2 → k * r ≤ M * E →
    0 < E → 0 < σ → σ ≤ 1 → 1 ≤ σ * E → 0 ≤ d → 0 < t → 0 < μ →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * E →
    Small P E σ d t μ R p q a b →
    r * ((k : ℝ) * (2 - (p + q)) -
      ((∫ y in Icc 0 (k + r), a y) + ∫ x in Icc 0 (k + r), b x)) + error P D C d t μ R a b ≤
      K * σ * E := by
  obtain ⟨A,pa,energy⟩ := exists_realPacking_angularEnergy_bound.{0}
  have pm := zero_lt_one.trans_le hm
  refine ⟨9 * M + 36 * (9 * A + 4) * M ^ 2 + 18 * D * M + 3 * C * M + 25 * M ^ 2,
    by positivity, ?_⟩
  intro k n r E σ d t μ R p q a b hk hr hu size pe ps us se nd pt pu P w h
  have km : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have cnt := count_bound hk hr hu size P
  have nw := P.waste_nonneg (by positivity) (by positivity)
  have en : P.angularEnergy + n * r ^ 2 ≤ (9 * A + 4) * M ^ 2 * E ^ 2 := by
    linarith only [energy _ P (by positivity) (by positivity), cnt,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nw w 2) pa.le]
  have charge : 36 * d * (P.angularEnergy + n * r ^ 2) ≤
      36 * (9 * A + 4) * M ^ 2 * σ * E := by
    linarith only [mul_le_mul_of_nonneg_left en nd,
      mul_le_mul_of_nonneg_left h.slope (show 0 ≤ (9 * A + 4) * M ^ 2 * E by positivity)]
  have cut : D * (6 * r) * P.waste / t ≤ 18 * D * M * σ * E := by
    rw [div_le_iff₀ pt]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h.ratio w nw (by positivity)) pd.le]
  have ringCost : C * r * (R + 6) ^ 2 * P.waste / μ ≤ 3 * C * M * σ * E := by
    rw [div_le_iff₀ pu]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h.clear w nw (by positivity)) pc.le]
  have small : k * (2 * r * d) ≤ 2 * M := by
    linarith only [mul_le_mul_of_nonneg_right size nd,
      mul_le_mul_of_nonneg_left (h.slope.trans us) pm.le]
  have cell : ((k : ℝ) + 1) * (2 * r * d) ≤ 4 * M := by
    linarith only [small, mul_le_mul_of_nonneg_right km (show 0 ≤ 2 * r * d by positivity)]
  have board : k * (2 * r * d) + r ≤ 3 * M := by linarith only [small, hu, hm]
  have cells := pow_le_pow_left₀ (by positivity) cell 2
  rw [mul_pow] at cells
  have elt := mul_le_mul_of_nonneg_right size ps.le
  have m := mul_le_mul_of_nonneg_left h.mass hr
  have e := mul_le_mul_of_nonneg_left h.energy hr
  unfold error slitError
  linarith only [charge, cut, ringCost, cells, pow_le_pow_left₀ (by positivity) board 2,
    mul_le_mul_of_nonneg_left se (sq_nonneg M), elt, m, e]

end SquarePacking.WastedSpace.Transition
