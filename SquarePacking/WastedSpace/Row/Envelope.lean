module

public import SquarePacking.WastedSpace.Row.Uniform
public import SquarePacking.WastedSpace.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The full range of limiting waste ratios on real sides -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles

theorem envelope_bound {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      orientationWaste 4 L / L ^ (3 / 5 : ℝ) ≤ 2 * sideCoefficient + ε := by
  have grow : Tendsto (fun L : ℝ => ⌊L⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [grow.eventually (upper pe),grow.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (0 : ℝ)] with L up hk hl
  let k := ⌊L⌋₊
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have le : (k : ℝ) ≤ L := Nat.floor_le hl
  have hr : L - k ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr le,by unfold k; linarith only [Nat.lt_floor_add_one L]⟩
  have cost := up _ hr
  change orientationWaste 4 (k + (L - k)) / (k : ℝ) ^ (3 / 5 : ℝ) ≤ _ at cost
  rw [add_sub_cancel] at cost
  have cap : profile k (L - k) ≤ coefficientAt (L - k) := by
    rw [coefficient_eq hr.2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
  have positive := (waste_nonneg hl).trans (minimumWaste_le_orientationWaste 4 hl)
  exact (div_le_div_of_nonneg_left positive (by positivity)
    (rpow_le_rpow pk.le le (by norm_num))).trans
      (cost.trans (add_le_add (cap.trans (coefficient_le hr)) le_rfl))

/-- The critical scale realizes every limiting value, including the two
endpoints. We divide by the actual side raised to the power 3/5. -/
theorem realize {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (2 * sideCoefficient)) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧
      Tendsto (fun k => minimumWaste (x k) / x k ^ (3 / 5 : ℝ)) atTop (𝓝 b) ∧
      Tendsto (fun k => orientationWaste 4 (x k) / x k ^ (3 / 5 : ℝ)) atTop (𝓝 b) := by
  let r := fun k : ℕ => b / 2 * (k : ℝ) ^ (-(2 / 5) : ℝ)
  have hr (k : ℕ) : 0 ≤ r k :=
    mul_nonneg (div_nonneg hb.1 (by norm_num)) (by positivity)
  have scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 (b / 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have pk : 0 < (k : ℝ) := by exact_mod_cast hk
    unfold r
    rw [mul_assoc,← rpow_add pk,neg_add_cancel,rpow_zero,mul_one]
  have lim := critical_waste_limit (Eventually.of_forall hr) scale
  rw [min_eq_left (by linarith only [hb.2] : b / 2 ≤ sideCoefficient),mul_div_cancel₀ b
    (by norm_num : (2 : ℝ) ≠ 0)] at lim
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  have ratio := ((Transition.shift_zero scale).div_atTop grow).const_add 1
  rw [add_zero] at ratio
  have power := ratio.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 5))
  rw [one_rpow] at power
  let x (k : ℕ) := (k : ℝ) + r k
  have change_scale (w : ℝ → ℝ) (h : Tendsto (fun k => w (x k) / (k : ℝ) ^ (3 / 5 : ℝ))
      atTop (𝓝 b)) : Tendsto (fun k => w (x k) / x k ^ (3 / 5 : ℝ)) atTop (𝓝 b) := by
    have step := h.div power one_ne_zero
    rw [div_one] at step
    apply step.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have pk : 0 < (k : ℝ) := by exact_mod_cast hk
    have ph := hr k
    have factor : (k : ℝ) * (1 + r k / k) = x k := by unfold x; field_simp
    rw [Pi.div_apply,← div_mul_eq_div_div,← mul_rpow pk.le (by positivity),factor]
  exact ⟨x,tendsto_atTop_mono (fun k => le_add_of_nonneg_right (hr k)) grow,
    change_scale minimumWaste lim.1,change_scale (orientationWaste 4) lim.2⟩

/-- The same interval and upper endpoint hold for any waste function
between the unrestricted and four-orientation minima. -/
theorem envelope (w : ℝ → ℝ) (lo : ∀ L ≥ 0, minimumWaste L ≤ w L)
    (hi : ∀ L ≥ 0, w L ≤ orientationWaste 4 L) :
    {b : ℝ | ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧
      Tendsto (fun k => w (x k) / x k ^ (3 / 5 : ℝ)) atTop (𝓝 b)} =
        Icc (0 : ℝ) (2 * sideCoefficient) ∧
    limsup (fun L : ℝ => w L / L ^ (3 / 5 : ℝ)) atTop = 2 * sideCoefficient := by
  let f := fun L : ℝ => w L / L ^ (3 / 5 : ℝ)
  have nonneg : ∀ᶠ L in atTop, 0 ≤ f L := by
    filter_upwards [eventually_ge_atTop 0] with L h
    exact div_nonneg ((waste_nonneg h).trans (lo L h)) (by positivity)
  have bound {ε : ℝ} (pe : 0 < ε) : ∀ᶠ L in atTop, f L ≤ 2 * sideCoefficient + ε := by
    filter_upwards [eventually_ge_atTop 0,envelope_bound pe] with L h cost
    exact (div_le_div_of_nonneg_right (hi L h) (by positivity)).trans cost
  have supply {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (2 * sideCoefficient)) :
      ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ Tendsto (f ∘ x) atTop (𝓝 b) := by
    obtain ⟨x,grow,h,g⟩ := realize hb
    refine ⟨x,grow,tendsto_of_tendsto_of_tendsto_of_le_of_le' h g ?_ ?_⟩
    · filter_upwards [grow.eventually (eventually_ge_atTop 0)] with k hk
      exact div_le_div_of_nonneg_right (lo _ hk) (by positivity)
    filter_upwards [grow.eventually (eventually_ge_atTop 0)] with k hk
    exact div_le_div_of_nonneg_right (hi _ hk) (by positivity)
  constructor
  · ext b
    constructor
    · rintro ⟨x,grow,lim⟩
      exact ⟨ge_of_tendsto lim (grow.eventually nonneg),
        le_of_forall_pos_le_add fun _ pe => le_of_tendsto lim (grow.eventually (bound pe))⟩
    exact fun h => supply h
  have pc : 0 ≤ 2 * sideCoefficient := by unfold sideCoefficient; positivity
  obtain ⟨x,grow,lim⟩ := supply ⟨pc,le_rfl⟩
  refine le_antisymm (le_of_forall_pos_le_add fun _ pe => limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ nonneg) (bound pe)) ?_
  exact lim.limsup_eq.symm.le.trans (grow.limsup_comp_le_limsup
    (isCoboundedUnder_le_of_eventually_le _ (nonneg.filter_mono grow))
    (isBoundedUnder_of_eventually_le (bound zero_lt_one)))

end SquarePacking.WastedSpace.Row
