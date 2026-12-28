module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Board
public import SquarePacking.WastedSpace.SharpWaste.Spans.Normalized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Apply the common budget at a fixed slack

The construction must work after adjustment of the working ends.
It can use the resulting variation bound when selecting columns and
rows. It need not choose a measure on a piece before the adjustment.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Filter FourAngles Asymptotics

/-- The data needed after the ends of the intervals have been chosen. -/
def Samples {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L) {α : Type} [Fintype α]
    (Q : α → Tube P.pinwheelCompletion δ) (R : α → Work) (r s E u : ℝ)
    (spec : Specification := usual r) :=
  ∃ (β : Type) (_ : Fintype β) (long : α → Bool) (m ε W e k N c μ : ℝ) (Y : β → Batch e N),
    0 ≤ k ∧ 0 < e ∧ 0 < N ∧ 0 ≤ c ∧ Selection Q R long L m ε W k e ∧
    (∑ j, (Y j).cost) ≤ c * E ∧ AssignedEnds long Q R Y ∧
    max (multiplier m ε u - 2) 0 * spec.bound + 25 * c * (k / N) ≤ s ∧
    ∀ ν : α → Measure ℝ,
      (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) →
      six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * (P.waste / E) + s) →
      ∀ d, spec.test P Q R long W μ ν d r s E

/-- The order of choices in stage, with no convergence assumption on the six terms. -/
def WindowSupply (r : ℝ) (spec : Specification := usual r)
    (boards : ℕ → ℝ := fun k => k + r) :=
  ∀ s > (0 : ℝ), ∀ K J A : ℝ, 0 < K → 0 < J → 0 < A →
    ∃ u ξ : ℝ, 0 < u ∧ 0 < ξ ∧ ∀ ρ > (0 : ℝ), ∃ D > (0 : ℝ),
    ∀ h δ₀ : ℝ, 0 < h → 0 < δ₀ → ∀ᶠ k : ℕ in atTop,
    let L := boards k
    let E := L ^ (3 / 5 : ℝ)
    ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste / E ≤ spec.bound →
      ∃ (δ : ℝ) (α : Type) (_ : Fintype α) (Q : α → Tube P.pinwheelCompletion δ)
        (a b : α → ℝ),
        0 < δ ∧ δ ≤ δ₀ ∧ Parallel Q ∧
        (∀ i, ∃ q B, (Q i).Scaled q K J A ρ ξ D h B) ∧
        (∀ i, (Q i).l + 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ (Q i).r - 3) ∧
        ∀ R : α → Work,
          (∀ i, (R i).first ∈ Icc (a i - 1 / 4) (a i) ∧ (R i).last ∈ Icc (b i) (b i + 1 / 4)) →
          δ ≤ Real.pi / 8 → (∃ η κ, ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
          (∀ i, (Q i).total (R i) ≠ ∞) → Samples P Q R r s E u spec

variable {r : ℝ}

theorem WindowSupply.families_on {spec : Specification} {boards : ℕ → ℝ}
    (supply : WindowSupply r spec boards) (grow : Tendsto boards atTop atTop) :
    SpanFamilies r spec boards := by
  intro s hs
  obtain ⟨K,J,_,A,hk,hj,_,ha,price⟩ := stage
  obtain ⟨u,ξ,pu,pξ,fit⟩ := supply s hs K J A hk hj ha
  obtain ⟨ρ,pρ,trim⟩ := price u ξ pu pξ
  obtain ⟨D,pD,f⟩ := fit ρ pρ
  obtain ⟨h,ph,δ₀,pδ,t⟩ := trim D pD
  filter_upwards [f h δ₀ ph pδ,grow.eventually (eventually_gt_atTop 0)] with k data pl
  intro L E n P low
  have pe : 0 < E := Real.rpow_pos_of_pos pl _
  obtain ⟨δ,α,i,Q,a,b,hp,hd,dis,scaled,room,run⟩ := data P low
  obtain ⟨R,near,small,ready,fin,work⟩ := t P pl.le hp hd dis scaled a b room
  obtain ⟨β,j,long,m,ε,W,e,k₀,N,c,μ,Y,nk,pe',pn,nc,sel,cost,ends,err,spans⟩ :=
    run R near small ready fin
  obtain ⟨ν,law,bound⟩ := work nk pe' pn nc pe sel Y cost ends
  have good : six Q R long W μ ν / ENNReal.ofReal E ≤
      ENNReal.ofReal (2 * (P.waste / E) + s) := by
    apply (bound μ).trans
    apply ENNReal.ofReal_le_ofReal
    have nw := div_nonneg (P.waste_nonneg pl.le pl.le) pe.le
    have excess := mul_le_mul (le_max_left (multiplier m ε u - 2) (0 : ℝ)) low nw
      (le_max_right ..)
    linarith only [err,excess]
  exact ⟨δ,α,i,Q,R,long,W,μ,ν,dis,law,⟨m,ε,k₀,e,sel⟩,good,spans ν law good⟩

theorem WindowSupply.families {spec : Specification} (supply : WindowSupply r spec)
    (hr : 0 < r) : SpanFamilies r spec :=
  supply.families_on (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le)
    tendsto_natCast_atTop_atTop)

theorem WindowSupply.asymptotic (supply : WindowSupply r) (hr : 0 < r) (hu : r < 1) :
    (fun k : ℕ => minimumWaste (k + r)) ~[atTop]
        (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) ∧
    (fun k : ℕ => orientationWaste 4 (k + r)) ~[atTop]
        (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) :=
  (supply.families hr).asymptotic hr hu

end SquarePacking.WastedSpace.SharpWaste.Spans
