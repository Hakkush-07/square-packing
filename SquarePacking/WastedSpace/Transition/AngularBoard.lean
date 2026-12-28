module

public import SquarePacking.WastedSpace.Transition.ContactBudget
public import SquarePacking.WastedSpace.SharpWaste.Spans.MatchedTests
public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonArea
import Mathlib.Tactic.Linarith

/-! # Uniform window estimates for small shifts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter FourAngles
open Charging Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ} {P : Packing (Fin n) L L}

/-- The exceptional sets can be fixed before selecting the windows. -/
def SafeBoard (P : Packing (Fin n) L L) (a x q : ℝ) (S : Set Point) :=
  Quiet P S (3 * x ^ 2) (1 / x ^ 7) ∧
  ∃ X : TransportDirection → Set ℝ, (∀ d, volume (X d) ≤ ENNReal.ofReal (q * x ^ 30)) ∧
    ∀ {s r δ M α N k K J A ρ ξ D h γ Z : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
    ∀ f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z,
      ∀ i, full f X i = true → Far (windows f i) a (3 * x ^ 2) S

def AngularCost (P : Packing (Fin n) L L) (a x σ v : ℝ) (S : Set Point) :=
  ∃ B T U V : ℝ, Transition.Spans (fraction P .horizontal) B T ∧
    Transition.Spans (fraction P .vertical) U V ∧
    ∃ (F : Contacts P a S v) (δ : ℝ), B + T + U + V ≤ F.amount δ / x ^ 18 + σ

private theorem widths {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {η κ : ℝ} (hx : 1 ≤ x) (sg : γ ≤ 1 / 10)
    (ready : ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H) :
    ∀ i, ∀ u ∈ Icc (R i).first (R i).last, (windows f i).width u ≤ 3 * x ^ 2 := by
  intro i u hu
  obtain ⟨_,_,data⟩ := ready i
  have live := extends_time data hu
  rcases i with ⟨j,i|i⟩
  · have info := (f j).retained.tube i
    change u ∈ Icc ((f j).large i).l ((f j).large i).r at live
    rw [info.start,info.stop] at live
    have width := ((f j).retained.retained i).2.2.1 u live
    rw [cell_width] at width
    have one : 1 / x ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hx) (by positivity)
    change ((f j).large i).width u ≤ _
    rw [Tube.width,info.left,info.right,info.pos]
    linarith only [(abs_le.mp width).2,one,one_le_pow₀ (n := 2) hx]
  exact (short_width (f j) sg i u live).1

/-- All tolerances, including the minimum contact width, are fixed
before the size, the offset and the packing. -/
theorem angular_board {σ : ℝ} (hm : 1 ≤ M) (ps : 0 < σ) :
    ∃ q a₀ v : ℝ, 0 < q ∧ 0 < a₀ ∧ 0 < v ∧
    ∀ᶠ x : ℝ in atTop, ∀ {k n : ℕ} {a : ℝ}, 0 ≤ a → a ≤ a₀ → x ^ 30 = (k : ℝ) + a →
    ∀ P : Packing (Fin n) (x ^ 30) (x ^ 30), P.waste ≤ M * x ^ 18 →
    ∀ S : Set Point, SafeBoard P a x q S → AngularCost P a x σ v S := by
  have pc := zero_lt_one.trans_le hm
  obtain ⟨ε,q,a₀,pe,se,pq,pa₀,tests⟩ := matched_budget hm (half_pos ps)
  obtain ⟨K,J,_,A,hk,hj,_,hA,prepare⟩ := contact_stage
  obtain ⟨j,search,err,large⟩ := (tests.and
    (((stage_loss M).eventually (gt_mem_nhds pe)).and (eventually_ge_atTop 10))).exists
  let b := (j : ℝ)
  have hb : 10 ≤ b := by unfold b; exact_mod_cast large
  have bp : 0 < b := by linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) hb
  obtain ⟨ρ,v,pr,pv,stage⟩ := prepare b⁻¹ (b⁻¹ ^ 4) pg (by positivity)
  obtain ⟨D,pD,dp,price,scale⟩ := price_choice hk hj hA ρ b⁻¹ b (b ^ 3)
  obtain ⟨h,ph,δ₀,pd,fit⟩ := stage D pD
  obtain ⟨t,pt,fine⟩ := accuracy_choice ph
  obtain ⟨α,⟨pa,small⟩,ready⟩ := search K D hk pD t pt
  obtain ⟨sa,accuracy⟩ := fine α small
  obtain ⟨B,Z,pb,pz,supply⟩ := common_scale pc pg sg
    (show 0 ≤ b⁻¹ ^ 4 by positivity) (by positivity) bp.le dp price scale ph pd
    (le_refl 10) pa sa accuracy
  have nu : 0 ≤ missingPrice M B (b ^ 3) := by unfold missingPrice; positivity
  refine ⟨q,a₀,v,pq,pa₀,pv,?_⟩
  filter_upwards [ready _ Z nu pz,supply,eventually_ge_atTop 1] with x run data px
  intro k n a ha hu side P low S safe
  have p := zero_lt_one.trans_le px
  have hl : 0 ≤ x ^ 30 := by positivity
  let δ := 1 / x ^ 2
  have hi : δ ≤ 1 / x := one_div_le_one_div_of_le p (by nlinarith)
  obtain ⟨hp,hd,cut,make⟩ := data δ le_rfl hi
  obtain ⟨s,r,start,stop,f,anchors⟩ := make P low
  have g := anchors.guaranteed hl px pb (by positivity) pc low (by linarith) (by linarith)
  obtain ⟨dis,scaled,room⟩ := stage_data f (by linarith)
  obtain ⟨R,near,hs,⟨η,κ,prepared⟩,fin,pay⟩ := fit P hl hp hd dis scaled
    (fun i => (windows f i).l + 2) (fun i => (windows f i).r - 3)
    (fun i => ⟨le_rfl,room i,le_rfl⟩)
  have adj : ∀ i, Adjusted (windows f i) (R i) := near
  have sel := Joint.selection f (by positivity) pg sg (by linarith) (by linarith) adj
  have ends := Joint.ends f (by linarith) (by linarith) (by linarith) adj
  have cost : (∑ j, (f j).batch.cost) ≤ 2 * (diskArea 200).toReal * M * x ^ 18 := by
    rw [mul_assoc _ M]
    exact (Joint.charge f).trans (mul_le_mul_of_nonneg_left low (by positivity))
  obtain ⟨ν,law,budget,paid⟩ := contact_budget hl hp hs prepared fin pay pg.le
    (by linarith) (show 0 ≤ 1 / x ^ 7 by positivity) bp.le (by positivity) (by positivity)
    (by positivity) (by positivity) low (le_of_lt err) sel (widths px sg prepared)
    (fun j => (f j).batch) cost ends
  obtain ⟨quiet,X,width,far⟩ := safe
  obtain ⟨F,actual⟩ := paid a S quiet (full f X) (full_long f X) (far hp hs f)
  have bound := sections f hl hp hs (by positivity) (by positivity) bp.le (by nlinarith)
    (by positivity) pg sg (by linarith) (by linarith) adj prepared
  obtain ⟨B₁,T,U,V,one,two,_,le⟩ := run ha hu side le_rfl hi cut P low start stop f
    anchors g R adj ⟨η,κ,prepared⟩ fin ν law budget X width bound
  refine ⟨B₁,T,U,V,one,two,F,δ,le.trans ?_⟩
  exact (add_le_add_left actual _).trans (by linarith only [se])

end SquarePacking.WastedSpace.Transition
