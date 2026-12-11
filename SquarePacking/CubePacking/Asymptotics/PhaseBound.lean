module

public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.WastedSpace.UniformWaste
import SquarePacking.WastedSpace.Seam
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Optimizing the cubic boundary phase estimate -/

public section
noncomputable section

namespace SquarePacking.HypercubePacking

/-- The numerical estimate obtained from the total boundary flux and the smoothed
divergence bound, before choosing the angular cutoff. Here the deficit is for the
particular packing, including at integer sides. -/
@[expose] def CubicPhaseBalance (A τ₀ : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ, Packing 3 (Fin n) L → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    L ^ 2 * boundaryPhaseDefect L ≤ A * ((L ^ 3 - n) / τ + L * τ * (L ^ 3 - n))

private theorem optimized_phase {A τ₀ : ℝ} (hA : 0 < A) (ht : 0 < τ₀)
    (balance : CubicPhaseBalance A τ₀) :
    ∃ c > (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
      c * L ^ (3 / 2 : ℝ) * boundaryPhaseDefect L ≤ minimumWaste 3 L := by
  let C := A * (1 / τ₀ + τ₀)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / C, by positivity, ?_⟩
  intro L hL
  have hL₀ : 0 < L := by linarith
  let r := Real.sqrt L
  have hr : 0 < r := Real.sqrt_pos.mpr hL₀
  have hr' : 1 ≤ r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hs : r ^ 2 = L := Real.sq_sqrt hL₀.le
  obtain ⟨P⟩ := packingNumber_attained 3 L
  have h := balance L hL _ P (τ₀ / r) (div_pos ht hr) ((div_le_iff₀ hr).mpr (by nlinarith))
  change L ^ 2 * boundaryPhaseDefect L ≤ A * (minimumWaste 3 L / (τ₀ / r) +
    L * (τ₀ / r) * minimumWaste 3 L) at h
  have hp : L ^ (3 / 2 : ℝ) = L * r := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hleft : r * (L ^ (3 / 2 : ℝ) * boundaryPhaseDefect L) = L ^ 2 * boundaryPhaseDefect L := by
    rw [hp]; linear_combination (L * boundaryPhaseDefect L) * hs
  have hright : A * (minimumWaste 3 L / (τ₀ / r) + L * (τ₀ / r) * minimumWaste 3 L) =
      r * (C * minimumWaste 3 L) := by
    dsimp only [C]
    field_simp
    rw [← hs]
    ring
  rw [← hleft, hright] at h
  have h' := le_of_mul_le_mul_left h hr
  calc
    _ = (L ^ (3 / 2 : ℝ) * boundaryPhaseDefect L) / C := by ring
    _ ≤ _ := (div_le_iff₀ hC).mpr (by linarith)

/-- The uniform wasted-volume lower bound of the paper follows for every real side
from its cubic boundary estimate. The latter is an explicit geometric input. -/
theorem minimumWaste_three_of_phase_balance {A τ₀ : ℝ} (hA : 0 < A) (ht : 0 < τ₀)
    (balance : CubicPhaseBalance A τ₀) :
    ∃ c > (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
      c * L ^ (3 / 2 : ℝ) * integerDistance L ≤ minimumWaste 3 L := by
  obtain ⟨c, hc, h⟩ := optimized_phase hA ht balance
  refine ⟨4 * c, by positivity, fun L hL => ?_⟩
  have h' := mul_le_mul_of_nonneg_left (boundaryPhaseDefect_bounds L).1
    (show 0 ≤ c * L ^ (3 / 2 : ℝ) by positivity)
  linarith [h L hL]

/-- At half integers the boundary phase has magnitude two. -/
theorem minimumWaste_three_halfInteger_of_phase_balance {A τ₀ : ℝ} (hA : 0 < A) (ht : 0 < τ₀)
    (balance : CubicPhaseBalance A τ₀) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      c * (k : ℝ) ^ (3 / 2 : ℝ) ≤ minimumWaste 3 (halfSide k) := by
  obtain ⟨c, hc, h⟩ := optimized_phase hA ht balance
  refine ⟨2 * c, by positivity, fun k hk => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkhalf : (k : ℝ) ≤ halfSide k := by dsimp [halfSide]; linarith
  have hb := h (halfSide k) (hk'.trans hkhalf)
  rw [boundaryPhaseDefect, halfSide_phase_defect] at hb
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg k) hkhalf (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith [mul_le_mul_of_nonneg_left hpow hc.le]

end SquarePacking.HypercubePacking
