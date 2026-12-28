module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryAvailable
public import SquarePacking.WastedSpace.SharpWaste.Gap.SampledSequence
public import SquarePacking.WastedSpace.SharpWaste.Gap.OffTests
public import SquarePacking.WastedSpace.SharpWaste.Gap.ThinSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The occupation estimate on actual near-sharp boards -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint FourAngles

/-- Preserve the strip and section witnesses while imposing the history test. -/
def HistoryRuns {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (r H ε θ e q τ radius err : ℝ) (g stride d : ℕ) :=
  let m := stride * d
  let x := rootScale L
  let a := optimizer r
  let S : ℝ := 2 * (1 - r) / a ^ 2
  let η : ℝ := 10 * (S + 1) / m
  let B := H + 14
  let w := x ^ 12 / (m * a)
  ∃ δ p σ b : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧ 0 < p ∧
    σ ∈ Ioc 0 b ∧ b ∈ Ioc 0 e ∧ ClockBoard P δ p x a r q B σ b positive ∧
    w ∈ Ioc 0 (x ^ 12) ∧ ∃ y l u z i j sign,
      ClockSection P δ p x a r σ B w b positive .vertical y l u ∧
      ClockSection P δ p x a r σ B w b positive .horizontal z i j ∧
      |sign| = 1 ∧ (∀ v ∈ Icc l u, L / 8 ≤ sign * (v - z)) ∧
      MeshWidths P δ p y l u w (η * x ^ 24) .vertical ∧
      MeshWidths P δ p z i j w (η * x ^ 24) .horizontal ∧
      2 * (q * (1 / x ^ 6)) < p ∧
      ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
        ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
          RunData f R p q S σ B η τ y l u z i j w e (1 / m) ∧
          StripControl P (f false).flow x z sign H θ ε ∧
          (∃ t, SingleHigh P.pinwheelCompletion δ t p ∧ 2 * t ≤ p) ∧
          4 * p ≤ 1 / x ^ 2 ∧
          ∃ β Q, PhaseBand P r H ε β ∧ OffSlope P δ (4 * a / x ^ 12) p Q ∧
          OffLines (η * x ^ 24 / 4) (AvoidsArea (f false).flow L z (τ * x ^ 12) Q) ∧
          ThinSamples f z H θ a η b positive g stride d ∧
          HistoryAvailable f R p q a S η τ B z i j b radius err positive g stride d

set_option maxHeartbeats 800000 in
-- Keep the same dependent family of matched fields through both selections.
theorem history_runs {r radius err : ℝ} (hr : 0 < r) (hu : r < 1)
    (pr : 1 ≤ radius) (pe : 0 < err) :
    ∀ᶠ d : ℕ in atTop, ∀ {g stride : ℕ}, 0 < g → 0 < stride →
    g / (d : ℝ) ≤ 1 → 1 / (d : ℝ) ≤ (g / (d : ℝ)) ^ 3 → 1 / (d : ℝ) ≤ 1 / 2 →
    ∀ {H ε θ e q τ : ℝ}, e ≤ 1 → τ ∈ Ioc 0 (e / ((stride * d : ℕ) * optimizer r)) →
    0 ≤ H → 0 < θ →
    let η := 10 * (2 * (1 - r) / optimizer r ^ 2 + 1) / ((stride * d : ℕ) : ℝ)
    ThinGrid H θ (optimizer r) η g d → stride * e ≤ η →
    ∀ᶠ k : ℕ in atTop, let L := (k : ℝ) + r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), SampledRuns P r H ε θ e q τ g stride (stride * d) →
        (∃ β, PhaseBand P r H ε β) → HistoryRuns P r H ε θ e q τ radius err g stride d := by
  obtain ⟨C,pc,bits⟩ := clean_bits
  obtain ⟨D,pd',entries⟩ := label_budget
  obtain ⟨V,pv,flux⟩ := total_flux
  let a := optimizer r
  let S := 2 * (1 - r) / a ^ 2
  let M := |coefficientAt r| + 1
  let A := bitScale C M a
  have pa : 0 < a := optimizer_pos hu
  have pm : 0 < M := by unfold M; positivity
  have na : 0 ≤ A := by unfold A bitScale; positivity
  have grow : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,grow.eventually (eventually_ge_atTop (1 / a)),
    grow.eventually (eventually_ge_atTop (historyFactor A S / err / a))] with d pd fine price
  have small : historyFactor A S / (d * a) ≤ err := by
    exact (div_le_iff₀ (by positivity)).mpr (by
      linarith only [(div_le_iff₀ pe).mp ((div_le_iff₀ pa).mp price)])
  intro g stride pg pk block tiny half H ε θ e q τ unit time ph pt η' ready acc
  let m := stride * d
  let η := 10 * (S + 1) / m
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have pn : 0 < η := by unfold η m; positivity
  have roots := root_grows hr
  filter_upwards [(large_side hr).eventually (eventually_ge_atTop 1),
    roots.eventually (eventually_ge_atTop 2),roots.eventually (eventually_ge_atTop (V * M)),
    roots.eventually (eventually_ge_atTop (2 * (d * a))),
    roots.eventually (eventually_ge_atTop (24 * g * V * M / err)),
    roots.eventually (eventually_ge_atTop (2 * testScale (D * M) A τ radius / η)),
    roots.eventually (off_tests (E := D * M) pa pm.le time.1 pn),
    roots.eventually (thin_side H (D * M) g d a pt)]
      with k hl' hx size wide reuse large select scale
  intro L n P sample phase
  obtain ⟨β,band⟩ := phase
  let x := rootScale L
  have hl : 0 ≤ L := zero_le_one.trans hl'
  have one : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have px : 0 < x := zero_lt_one.trans_le one
  obtain ⟨δ,p,σ,b,positive,hp,cap,pp,cs,cb,board,step,y,l,u,z,i,j,sign,row,col,
    orient,far,wh,wv,sep,s,v,M',α,N,k',K,J,A',ρ,ξ,D',h,γ,Z,f,R,data,strip,
    ⟨t,single,low⟩,speed,mesh⟩ := sample
  have cheap : P.waste ≤ M * x ^ 18 := by
    obtain ⟨_,_,c,hc,_,_,_,_,est,_⟩ := board.2.2.1
    rw [(root_laws hl').2.1] at est
    exact est.trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_abs_self _) (hc.2.trans (cs.2.trans (cb.2.trans unit)))) (by positivity))
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨Q,bit,clean,area⟩ := bits P hl hp hs pp low single .vertical
  have start := data.1.1
  have stop := data.1.2.1
  obtain ⟨cost,budget,mass⟩ := entries P hl hp cap .horizontal (r := v) (f false).flow
    (by linarith) (by linarith)
  have area' := area.trans (ENNReal.ofReal_le_ofReal
    (bit_scale one pp pa pc pm.le board.1.1 cheap))
  have mass' : (∫ y, cost y) ≤ D * M * x ^ 18 := by
    rw [mul_assoc]
    exact mass.trans (mul_le_mul_of_nonneg_left cheap pd'.le)
  have flow := (flux P hl hp hs .vertical).trans (ENNReal.ofReal_le_ofReal
    (show V * P.waste ≤ x ^ 24 by
      apply (mul_le_mul_of_nonneg_left cheap pv.le).trans
      have h : V * M ≤ x ^ 6 := size.trans (le_self_pow₀ one (by decide))
      linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg px.le 18)]))
  have paid : 24 * g * (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (err * x ^ 24) := by
    have h : 24 * g * V * M ≤ x ^ 6 * err :=
      (div_le_iff₀ pe).mp (reuse.trans (le_self_pow₀ one (by decide)))
    apply (mul_le_mul_right (flux P hl hp hs .vertical) _).trans
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg px.le 18),
        mul_le_mul_of_nonneg_left cheap (by positivity : 0 ≤ 24 * g * V)])
  have hz : z ∈ Icc 0 L := ⟨by linarith [col.1.1],by linarith [col.1.2]⟩
  obtain ⟨eq,shape,_⟩ := band board speed
  have pair := matched_transverse f hl hp cap false
  have room : Icc (0 : ℝ) L ⊆ Icc s v := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨Q',clear,safe⟩ :=
    select (f := f) hl hp cap shape cheap budget pair.other (room hz) room mass'
  rw [eq] at clear
  refine ⟨δ,p,σ,b,positive,hp,cap,pp,cs,cb,board,step,y,l,u,z,i,j,sign,row,col,
    orient,far,wh,wv,sep,s,v,M',α,N,k',K,J,A',ρ,ξ,D',h,γ,Z,f,R,data,strip,
    ⟨t,single,low⟩,speed,β,Q',band,clear,safe,?_,?_⟩
  · exact thin_samples pair budget (room hz) px pa pg pk pd ph ready
      ((mul_le_mul_of_nonneg_left cb.2 (Nat.cast_nonneg stride)).trans acc) scale mass'
  exact mesh.history pair budget hz room hx pa pk pd pn na
    ⟨time.1,time.2.trans (div_le_div_of_nonneg_right unit (by positivity))⟩ wide
    ((div_le_iff₀ pa).mp fine) pr clean area' mass' (by positivity) flow
    (fun z => (single_velocity hl hp hs pp single .vertical z).trans speed)
    ps pp board.1.2 block tiny half pg hl hp hs pe.le paid large small

end SquarePacking.WastedSpace.SharpWaste.Gap
