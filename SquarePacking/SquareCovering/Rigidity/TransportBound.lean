module

public import SquarePacking.SquareCovering.Rigidity.Current.Residual
public import SquarePacking.SquareCovering.Rigidity.Transport
public import SquarePacking.SquareCovering.Rigidity.Away
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The covering transport estimate and the unrestricted tilt-band bound -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Current Fourier

private def constant (A W P : ℝ) :=
  8 * A + 10 * W + (68 * A + 28 * W) * P + 32 * W * A * P ^ 2

private theorem costs {m : ℕ} {E F P A W : ℝ} (hm : 4 ≤ (m : ℝ)) (he : 0 ≤ E)
    (hf : 0 ≤ F) (hp : 0 < P) (ha : 0 < A) (hw : 0 ≤ W) (bill : F ≤ P * E) :
    2 * allowance m E F W A + A / m * (m * (4 * F)) ≤
      constant A W P * (E * √(m : ℝ) + E ^ 2 / m) := by
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have sp : 0 < √(m : ℝ) := by positivity
  have one : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hm])
  have am : A / m ≤ A := div_le_self ha.le (by linarith only [hm])
  have eq : 2 * allowance m E F W A + A / m * (m * (4 * F)) =
      (8 * (A / m) + 10 * W) * E + 36 * A * F +
      (16 * (A + A / m) + 28 * W) * (√(m : ℝ) * F) + 32 * W * A * (F ^ 2 / m) := by
    unfold allowance radius
    dsimp
    field_simp
    ring_nf
    simp only [Real.sq_sqrt mp.le]
    ring
  rw [eq]
  calc
    _ ≤ (8 * A + 10 * W) * (E * √(m : ℝ)) + 36 * A * (P * E * √(m : ℝ)) +
        (16 * (A + A) + 28 * W) * (√(m : ℝ) * (P * E)) +
        32 * W * A * ((P * E) ^ 2 / m) := by
      have g : F ≤ P * E * √(m : ℝ) :=
        bill.trans (le_mul_of_one_le_right (by positivity) one)
      have u : E ≤ E * √(m : ℝ) := le_mul_of_one_le_right he one
      gcongr
    _ ≤ _ := by
      unfold constant
      simp only [div_eq_mul_inv]
      linarith only [(by positivity :
        0 ≤ (8 * A + 10 * W + (68 * A + 28 * W) * P) * (E ^ 2 * (m : ℝ)⁻¹)),
        (by positivity : 0 ≤ 32 * W * A * P ^ 2 * (E * √(m : ℝ)))]

/-- The full covering estimate, with one absolute constant for all
finite covers, both axes and every integer averaging radius at least four. -/
theorem transport_estimate : ∃ K > (0 : ℝ), TransportEstimate K := by
  obtain ⟨P, hp, supply⟩ := exists_control
  obtain ⟨A, ha, grad⟩ := gradient_bounds
  refine ⟨constant A ‖frequency 1‖ P, by unfold constant; positivity, ?_⟩
  intro n t L hl c m hm d E J
  have l := zero_le_one.trans hl
  have he : 0 ≤ E := by simpa [E, sq] using c.area_le_card l l
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  obtain ⟨f, h, bill⟩ := supply l c
  obtain ⟨hx, hy⟩ := grad d mp
  have h₁ : Tap (gradient d 1 (0, 1)) 1 A := by
    simpa using (grad d (m := 1) (by norm_num)).2
  obtain ⟨i, pay⟩ := transport_cost h l c hm ha hx hy h₁
  refine ⟨potential t L m d, drift t L m d, rotation t L m d,
    ⟨potential_regular c mp d, drift_regular t L mp d, potential_le c mp d,
      fun _ => potential_incoming mp d, potential_edges mp d, i⟩,
    fun _ => potential_interior mp d, ?_⟩
  exact pay.trans (costs hm he (integral_nonneg h.nonneg) hp ha (norm_nonneg _) bill)

theorem band_estimate : ∃ K > (0 : ℝ), ∃ u₀ > (0 : ℝ), BandEstimate K u₀ := by
  obtain ⟨K, hk, est⟩ := transport_estimate
  exact est.bands hk

end Rigidity

/-- A uniform lower bound for every positive orientation budget. Only the
shortfall to the next integer needs to be bounded below. -/
theorem excess_away_from_next_integer {δ : ℝ} (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℝ in atTop, δ ≤ ⌈L⌉₊ - L →
      ∀ {b : ℕ∞}, 1 ≤ b → c * L ^ (3 / 5 : ℝ) ≤ excess b L := by
  obtain ⟨K, hk, u₀, hu, bands⟩ := Rigidity.band_estimate
  exact bands.away hk hu hd

end SquarePacking.SquareCovering
