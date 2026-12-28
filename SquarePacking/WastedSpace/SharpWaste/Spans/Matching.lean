module

public import SquarePacking.WastedSpace.SharpWaste.Spans.MatchedTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both families meet the hypotheses of the common budget

The two families use the same angle scale as the straight-line energy
estimate. Only the span inequalities for the chosen families are assumed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging FourAngles Asymptotics

variable {a : ℝ}

theorem MatchedTests.supply_on {spec : Specification} {boards : ℕ → ℝ}
    (tests : MatchedTests a spec boards) (side : Tendsto boards atTop atTop)
    (pc : 0 < spec.bound) : WindowSupply a spec boards := by
  intro ε pos K J A hk hj hA
  obtain ⟨j,search,err,large⟩ := ((tests ε pos).and
    (((stage_loss spec.bound).eventually (gt_mem_nhds pos)).and (eventually_ge_atTop 10))).exists
  let b := (j : ℝ)
  have hb : 10 ≤ b := by unfold b; exact_mod_cast large
  have bp : 0 < b := by linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) hb
  refine ⟨b⁻¹,b⁻¹ ^ 4,pg,by positivity,?_⟩
  intro ρ pr
  obtain ⟨D,pD,dp,price,scale⟩ := price_choice hk hj hA ρ b⁻¹ b (b ^ 3)
  refine ⟨D,pD,?_⟩
  intro h δ₀ ph pd
  obtain ⟨t,pt,fine⟩ := accuracy_choice ph
  obtain ⟨M,α,pm,pa,small,ready⟩ := search K J A ρ D h hk hj hA pr pD ph t pt
  obtain ⟨sa,accuracy⟩ := fine α small
  obtain ⟨B,Z,pb,pz,supply⟩ := common_scale pc pg sg
    (show 0 ≤ b⁻¹ ^ 4 by positivity) (by positivity) bp.le dp price scale ph pd pm pa sa accuracy
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp side
  filter_upwards [ready B Z pb pz,grow.eventually supply,
    grow.eventually (eventually_ge_atTop 1),side.eventually (eventually_ge_atTop 1)]
      with k run data px hl
  obtain ⟨eq,energy,lo,hi⟩ := root_laws hl
  exact TestBoard.apply run pc hb pb pz (le_of_lt err) px eq energy (data _ lo hi)

theorem MatchedTests.supply_for {spec : Specification} (tests : MatchedTests a spec)
    (ha : 0 < a) (pc : 0 < spec.bound) : WindowSupply a spec :=
  tests.supply_on (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right ha.le)
    tendsto_natCast_atTop_atTop) pc

theorem MatchedTests.supply (tests : MatchedTests a) (ha : 0 < a) (hu : a < 1) :
    WindowSupply a :=
  tests.supply_for ha (show 0 < coefficientAt a from mul_pos (by norm_num) (optimizer_pos hu))

theorem MatchedTests.asymptotic (tests : MatchedTests a) (ha : 0 < a) (hu : a < 1) :
    (fun k : ℕ => minimumWaste (k + a)) ~[atTop]
        (fun k => coefficientAt a * (k : ℝ) ^ (3 / 5 : ℝ)) ∧
    (fun k : ℕ => orientationWaste 4 (k + a)) ~[atTop]
        (fun k => coefficientAt a * (k : ℝ) ^ (3 / 5 : ℝ)) :=
  (tests.supply ha hu).asymptotic ha hu

end SquarePacking.WastedSpace.SharpWaste.Spans
