module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Guaranteed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A shared contact budget at scale q x¹⁸
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint

/-- Both families use a single adjustment of their ends and a single
set of time measures. The contact estimate is relative to the actual
waste, with an additive allowance of ε times the moving scale. -/
theorem contact_windows {M ε : ℝ} (pm : 0 < M) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
    let b := (j : ℝ)
    ∃ K J A ρ D h τ : ℝ, 0 < K ∧ 0 < D ∧ 0 < τ ∧
    ∀ α : ℝ, 0 < α → α ≤ τ →
    ∃ B Z : ℝ, 0 < B ∧ 0 < Z ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {q : ℝ}, 0 < q → 1 ≤ q * x ^ 9 →
    ∀ {n : ℕ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)),
      P.waste ≤ M * q * x ^ 18 →
    let δ := 1 / x ^ 2
    δ ≤ slopeCutoffAngle ∧ ∃ s r : ℝ, s ≤ -10 ∧ q * x ^ 30 + 10 ≤ r ∧
    ∃ (f : Matched P x s r δ 10 α (b ^ 3) b K J A ρ (b⁻¹ ^ 4) D h b⁻¹ (Z * q))
      (R : Index f → Work) (ν : Index f → Measure ℝ),
      Anchors f B ∧ Guaranteed f (missingPrice M B (b ^ 3) * q) ∧
      (∀ i, Adjusted (windows f i) (R i)) ∧
      (∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H) ∧
      (∀ i, (windows f i).total (R i) ≠ ∞) ∧
      (∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν i)) ∧
      (∀ d, SectionBound (shortSet (windows f) (long f) d) (windows f) R
        ((Z * q * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * b * (1 / x ^ 6)))) ∧
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (q * x ^ 18) ≤
        ENNReal.ofReal (2 * (P.waste / (q * x ^ 18)) + ε) := by
  obtain ⟨K,J,_,A,hk,hj,_,ha,price⟩ := stage
  filter_upwards [(stage_loss M).eventually (gt_mem_nhds pe),eventually_ge_atTop 10]
    with j err large
  intro b
  have hb : 10 ≤ b := by unfold b; exact_mod_cast large
  have pb : 0 < b := by linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) hb
  obtain ⟨ρ,_,trim⟩ := price b⁻¹ (b⁻¹ ^ 4) pg (by positivity)
  obtain ⟨D,pD,dp,short,scale⟩ := price_choice hk hj ha ρ b⁻¹ b (b ^ 3)
  obtain ⟨h,ph,δ₀,pδ,prepare⟩ := trim D pD
  obtain ⟨τ,pt,fine⟩ := accuracy_choice ph
  refine ⟨K,J,A,ρ,D,h,τ,hk,pD,pt,?_⟩
  intro α pa small
  obtain ⟨sa,accuracy⟩ := fine α small
  obtain ⟨B,Z,pB,pZ,supply⟩ := common_scale_on pm pg sg
    (show 0 ≤ b⁻¹ ^ 4 by positivity) (by positivity) pb.le dp short scale
    ph pδ le_rfl pa sa accuracy
  refine ⟨B,Z,pB,pZ,?_⟩
  filter_upwards [supply,eventually_ge_atTop (1 : ℝ)] with x data hx
  intro q pq enough n P waste δ
  have px := zero_lt_one.trans_le hx
  have hl : 0 ≤ q * x ^ 30 := by positivity
  have pE : 0 < q * x ^ 18 := by positivity
  have low : P.waste / (q * x ^ 18) ≤ M := (div_le_iff₀ pE).mpr (by rwa [← mul_assoc])
  have hi : δ ≤ 1 / x := one_div_le_one_div_of_le px (by nlinarith)
  obtain ⟨hp,hd,cut,all⟩ := data δ le_rfl hi
  obtain ⟨s,r,start,stop,f,anchors⟩ := all q pq enough P waste
  have covers := anchors.guaranteed hl hx pB (by positivity) (mul_pos pm pq) waste
    (by linarith) (by linarith)
  rw [show missingPrice (M * q) B (b ^ 3) = missingPrice M B (b ^ 3) * q by
    unfold missingPrice; ring] at covers
  obtain ⟨dis,scaled,room⟩ := stage_data f (by linarith)
  obtain ⟨R,adj,hs,ready,fin,work⟩ := prepare P hl hp hd dis scaled
    (fun i => (windows f i).l + 2) (fun i => (windows f i).r - 3) (fun i => ⟨le_rfl,room i,le_rfl⟩)
  have sel := selection f (by positivity) pg sg (by linarith) (by linarith) adj
  have assign := ends f (by linarith) (by linarith) (by linarith) adj
  have cost : (∑ i, (f i).batch.cost) ≤ 2 * (diskArea 200).toReal * M * (q * x ^ 18) := by
    rw [mul_assoc _ M]
    exact (charge f).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ pE).mp low) (by positivity))
  obtain ⟨ν,law,bill⟩ := work pb.le (by positivity) (by positivity) (by positivity) pE sel
    (fun i => (f i).batch) cost assign
  refine ⟨cut,s,r,start,stop,f,R,ν,anchors,covers,adj,ready,fin,law,?_,?_⟩
  · obtain ⟨η,κ,ok⟩ := ready
    exact sections f hl hp hs (by positivity) (by positivity) pb.le (by nlinarith)
      (by positivity) pg sg (by linarith) (by linarith) adj ok
  apply (bill _).trans
  apply ENNReal.ofReal_le_ofReal
  have nw := div_nonneg (P.waste_nonneg hl hl) pE.le
  have excess := mul_le_mul (le_max_left (multiplier (1 - 5 * b⁻¹) b⁻¹ b⁻¹ - 2) (0 : ℝ))
    low nw (le_max_right ..)
  change max (multiplier (1 - 5 * b⁻¹) b⁻¹ b⁻¹ - 2) 0 * M +
    25 * (2 * (diskArea 200).toReal * M) * (b / b ^ 3) < ε at err
  linarith only [err,excess]

end SquarePacking.WastedSpace.BelowInteger
