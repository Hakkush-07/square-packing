module

public import SquarePacking.WastedSpace.Row.Interior
public import SquarePacking.WastedSpace.Transition.Beyond
import Mathlib.Tactic.Linarith

/-! # Uniform waste on a closed integer interval -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles

/-- Every packing beating the grid has to pay the entire angular
coefficient, even when the nominal grid cost is smaller. -/
theorem extra_lower {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r ∈ Icc (0 : ℝ) 1, ∀ {n : ℕ}, k ^ 2 < n →
      ∀ P : Packing (Fin n) (k + r) (k + r),
        coefficientAt r ≤ P.waste / (k : ℝ) ^ (3 / 5 : ℝ) + ε := by
  apply uniform_of_sequences
  intro k r c grow hr hc lim
  rcases hc.1.eq_or_lt with h | pc
  · subst c
    obtain ⟨a,pa,low⟩ := Transition.small_extra_lower pe
    filter_upwards [grow.eventually low,lim.eventually_le_const pa] with j bound small
    intro n hn P
    exact (coefficient_le (hr j)).trans (bound hn (hr j).1 small P)
  have h := half_pos pe
  have lo := moving_lower grow hr pc hc.2 lim (sub_lt_self (coefficientAt c) h)
  have hi := (coefficient_continuous.continuousAt.tendsto.comp lim).eventually_le_const
    (lt_add_of_pos_right (coefficientAt c) h)
  filter_upwards [lo,hi] with j cost cap
  intro n _ P
  have le := div_le_div_of_nonneg_right (minimumWaste_le P
    (add_nonneg (by positivity) (hr j).1)) (by positivity : 0 ≤ (k j : ℝ) ^ (3 / 5 : ℝ))
  change coefficientAt (r j) ≤ _ at cap
  linarith only [cap,cost,le]

theorem lower {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      profile k r ≤ minimumWaste (k + r) / (k : ℝ) ^ (3 / 5 : ℝ) + ε := by
  filter_upwards [extra_lower pe,eventually_ge_atTop 1] with k cost hk
  intro r hr
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases lt_or_ge (k ^ 2) (packingNumber (k + r) (k + r)) with extra | grid
  · obtain ⟨P⟩ := packingNumber_attained (k + r) (k + r)
    have le : profile k r ≤ coefficientAt r := by
      rw [coefficient_eq hr.2,mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
    simpa only [Packing.waste,Fintype.card_fin,minimumWaste] using le.trans (cost r hr extra P)
  have count : (packingNumber (k + r) (k + r) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast grid
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0 : ℝ) ≤ 2))
  apply le_trans _ (le_add_of_nonneg_right pe.le)
  rw [le_div_iff₀ (by positivity),Transition.grid_scale hk]
  unfold minimumWaste
  linarith only [count,sq_nonneg r]

/-- A common additive error, with both endpoints and the crossover
included. The orientations may be chosen separately for each side. -/
theorem uniform {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      |minimumWaste (k + r) / (k : ℝ) ^ (3 / 5 : ℝ) - profile k r| ≤ ε ∧
      |orientationWaste 4 (k + r) / (k : ℝ) ^ (3 / 5 : ℝ) - profile k r| ≤ ε := by
  filter_upwards [lower pe,upper pe] with k lo hi
  intro r hr
  have le := div_le_div_of_nonneg_right
    (minimumWaste_le_orientationWaste 4 (add_nonneg (by positivity : 0 ≤ (k : ℝ)) hr.1))
    (by positivity : 0 ≤ (k : ℝ) ^ (3 / 5 : ℝ))
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [lo r hr,hi r hr,le]

/-- For a moving fractional part with positive limit, both waste
ratios converge to the continuous angular coefficient. -/
theorem moving_limits {r : ℕ → ℝ} {c : ℝ} (pc : 0 < c)
    (hr : ∀ᶠ k in atTop, r k ∈ Icc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun k => minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ))
      atTop (𝓝 (coefficientAt c)) ∧
    Tendsto (fun k => orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ))
      atTop (𝓝 (coefficientAt c)) := by
  have price := Metric.tendsto_nhds.mp (profile_limit pc hr lim)
  suffices both : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      dist (minimumWaste (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) (coefficientAt c) < ε ∧
      dist (orientationWaste 4 (k + r k) / (k : ℝ) ^ (3 / 5 : ℝ)) (coefficientAt c) < ε from
    ⟨Metric.tendsto_nhds.mpr fun ε he => (both ε he).mono fun _ h => h.1,
      Metric.tendsto_nhds.mpr fun ε he => (both ε he).mono fun _ h => h.2⟩
  intro ε he
  filter_upwards [hr,uniform (half_pos he),price _ (half_pos he)] with k h cost near
  have close (w : ℝ) (bd : |w - profile k (r k)| ≤ ε / 2) :
      dist w (coefficientAt c) < ε := by
    apply (dist_triangle w (profile k (r k)) _).trans_lt
    rw [Real.dist_eq w]
    exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt bd near) (add_halves ε)
  exact ⟨close _ (cost _ h).1,close _ (cost _ h).2⟩

end SquarePacking.WastedSpace.Row
