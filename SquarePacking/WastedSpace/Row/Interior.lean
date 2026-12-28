module

public import SquarePacking.WastedSpace.Row.Profile
public import SquarePacking.WastedSpace.SharpWaste.Spans.AllSpans
import Mathlib.Tactic.Linarith

/-! # Moving fractional parts away from the lower endpoint -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles SharpWaste.Spans

theorem waste_nonneg {L : ℝ} (hl : 0 ≤ L) : 0 ≤ minimumWaste L := by
  obtain ⟨P⟩ := packingNumber_attained L L
  simpa only [Packing.waste,Fintype.card_fin,minimumWaste] using P.waste_nonneg hl hl

/-- A fixed energy threshold applies on the tail of any sequence
approaching an interior fraction. At the right endpoint area suffices. -/
theorem moving_lower {k : ℕ → ℕ} {r : ℕ → ℝ} {c b : ℝ}
    (grow : Tendsto k atTop atTop) (hr : ∀ j, r j ∈ Icc (0 : ℝ) 1)
    (pc : 0 < c) (hc : c ≤ 1) (lim : Tendsto r atTop (𝓝 c)) (hb : b < coefficientAt c) :
    ∀ᶠ j in atTop, b < minimumWaste (k j + r j) / (k j : ℝ) ^ (3 / 5 : ℝ) := by
  rcases hc.eq_or_lt with eq | lt
  · subst c
    rw [coefficient_eq le_rfl,sub_self,zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0),mul_zero] at hb
    exact Eventually.of_forall fun j => hb.trans_le (div_nonneg
      (waste_nonneg (add_nonneg (by positivity) (hr j).1)) (by positivity))
  obtain ⟨a,ca,ha,near,price⟩ := reference pc lt hb
  let boards := fun j => (k j : ℝ) + r j
  have big : Tendsto boards atTop atTop := tendsto_atTop_mono
    (fun j => le_add_of_nonneg_right (hr j).1) (tendsto_natCast_atTop_atTop.comp grow)
  have ok : ∀ᶠ j in atTop, ∃ l, Offset l (boards j) a := by
    filter_upwards [lim.eventually_const_le near,lim.eventually_le_const ca] with j lo hi
    exact ⟨k j,r j,⟨lo,hi⟩,rfl⟩
  filter_upwards [interval_lower (pc.trans ca) ha big ok price,
    grow.eventually (eventually_ge_atTop 1)] with j bound hk
  have pk : 0 < (k j : ℝ) := by exact_mod_cast hk
  have le : (k j : ℝ) ≤ boards j := le_add_of_nonneg_right (hr j).1
  exact bound.trans_le (div_le_div_of_nonneg_left (waste_nonneg (pk.le.trans le))
    (by positivity) (rpow_le_rpow pk.le le (by norm_num)))

/-- The four-orientation construction supplies the upper estimate
uniformly on the closed row. -/
theorem upper {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
      orientationWaste 4 (k + r) / (k : ℝ) ^ (3 / 5 : ℝ) ≤ profile k r + ε := by
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := tiny.const_mul 29130
  rw [mul_zero] at small
  filter_upwards [small.eventually_le_const pe,eventually_ge_atTop (32 * 512 ^ 20)] with k e hk
  intro r hr
  exact (Transition.upper hk hr.1 hr.2).trans (add_le_add le_rfl e)

end SquarePacking.WastedSpace.Row
