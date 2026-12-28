module

public import SquarePacking.WastedSpace.Transition.Upper
public import SquarePacking.WastedSpace.GridThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Limits on the critical scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Real Filter FourAngles
open scoped Topology

variable {r : ℕ → ℝ} {c : ℝ}

/-- Every finite scaled shift has the predicted upper bound, even with
four available orientations. -/
theorem limsup_bound (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c)) :
    limsup (fun k => orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop ≤
      2 * min c sideCoefficient := by
  refine le_of_forall_pos_le_add fun ε he => limsup_le_of_le ?_ (eventual_upper hr scale he)
  refine isCoboundedUnder_le_of_eventually_le _ (x := (0 : ℝ)) ?_
  filter_upwards [hr] with k h
  have pos : 0 ≤ k + r k := by positivity
  obtain ⟨P,_⟩ := orientationPackingNumber_attained 4 (k + r k)
  apply div_nonneg _ (by positivity)
  simpa only [Packing.waste, Fintype.card_fin, orientationWaste] using P.waste_nonneg pos pos

/-- For the lower bound it suffices to handle packings that beat the grid.
The same lower bound squeezes the minima for both orientation budgets. -/
theorem limits_of_extra (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c))
    (extra : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ n : ℕ, k ^ 2 < n →
      ∀ P : Packing (Fin n) (k + r k) (k + r k),
        2 * min c sideCoefficient ≤ P.waste / (k : ℝ) ^ (3 / 5 : ℝ) + ε) :
    Tendsto (fun k => minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (2 * min c sideCoefficient)) ∧
    Tendsto (fun k => orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop
      (𝓝 (2 * min c sideCoefficient)) := by
  suffices both : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      dist (minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) (2 * min c sideCoefficient) < ε ∧
      dist (orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ))
        (2 * min c sideCoefficient) < ε from
    ⟨Metric.tendsto_nhds.mpr fun ε he => (both ε he).mono fun _ h => h.1,
      Metric.tendsto_nhds.mpr fun ε he => (both ε he).mono fun _ h => h.2⟩
  intro ε he
  filter_upwards [eventually_ge_atTop 1, hr, extra _ (half_pos he),
    eventual_upper hr scale (half_pos he),
    scale.eventually_const_le (sub_lt_self c (show 0 < ε / 4 by positivity))] with k hk pos ex up lo
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ep : 0 < (k : ℝ) ^ (3 / 5 : ℝ) := by positivity
  have cmp := div_le_div_of_nonneg_right
    (minimumWaste_le_orientationWaste 4 (show 0 ≤ k + r k by positivity)) ep.le
  have low : 2 * min c sideCoefficient ≤
      minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) + ε / 2 := by
    rcases lt_or_ge (k ^ 2) (packingNumber (k + r k) (k + r k)) with big | few
    · obtain ⟨P⟩ := packingNumber_attained (k + r k) (k + r k)
      simpa only [Packing.waste, Fintype.card_fin, minimumWaste] using ex _ big P
    have a : (packingNumber (k + r k) (k + r k) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast few
    have b : 2 * (r k * (k : ℝ) ^ (2 / 5 : ℝ)) ≤
        minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ) := by
      rw [le_div_iff₀ ep, grid_scale hk]
      unfold minimumWaste
      linarith only [a, sq_nonneg (r k)]
    linarith only [lo, b, min_le_left c sideCoefficient]
  rw [Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith only [he, low, cmp, up]

/-- On a nonempty initial interval of scaled shifts the earlier grid
obstruction already gives exact capacity and both critical limits. -/
theorem plateau :
    ∃ a ∈ Ioc (0 : ℝ) sideCoefficient, ∀ {r : ℕ → ℝ} {c : ℝ},
      (∀ᶠ k in atTop, 0 ≤ r k) →
      Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c) → c < a →
      (∀ᶠ k in atTop, packingNumber (k + r k) (k + r k) = k ^ 2) ∧
      Tendsto (fun k => minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop (𝓝 (2 * c)) ∧
      Tendsto (fun k => orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ))
        atTop (𝓝 (2 * c)) := by
  obtain ⟨b, pb, grid⟩ := grid_plateau_two_fifths
  have pos : 0 < sideCoefficient := by unfold sideCoefficient; positivity
  refine ⟨min b sideCoefficient, ⟨lt_min pb pos, min_le_right ..⟩, ?_⟩
  intro r c hr scale hc
  obtain ⟨small, lt⟩ := lt_min_iff.mp hc
  have count : ∀ᶠ k in atTop, packingNumber (k + r k) (k + r k) = k ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hr, scale.eventually_lt_const small] with k hk h low
    have kp : 0 < (k : ℝ) := by exact_mod_cast hk
    refine (grid k _ hk h ?_).1
    rwa [rpow_neg kp.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  refine ⟨count, ?_⟩
  rw [← min_eq_left lt.le]
  apply limits_of_extra hr scale
  intro ε _
  filter_upwards [hr, count] with k h eq
  intro n hn P
  have a := P.card_le_packingNumber (by positivity) (by positivity)
  rw [Fintype.card_fin, eq] at a
  exact (hn.not_ge a).elim

end SquarePacking.WastedSpace.Transition
