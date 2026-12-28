module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Adding measured meshes to the outward strip estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint FourAngles

/-- All the witnesses of the strip theorem are retained. In particular
later exclusions for the phase argument use the very same fields. -/
def SampledRuns {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (r H ε θ e q τ : ℝ) (g stride m : ℕ) :=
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
          MeshAvailable f R p q a S η τ B z i j b positive g stride m

variable {r H ε θ e q τ ρ : ℝ} {g stride m : ℕ}

theorem StripRuns.sample {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    (run : StripRuns P r H ε θ e q τ m)
    (hu : r < 1) (ph : 0 ≤ H) (hl : 1 ≤ L)
    (cq : q ∈ Ioc 0 e) (time : τ ∈ Ioc 0 (e / (m * optimizer r)))
    (grid : GridScale (optimizer r) (2 * (1 - r) / optimizer r ^ 2) ρ g stride m)
    (acc : GridAccuracy (optimizer r) (2 * (1 - r) / optimizer r ^ 2) ρ e g stride m)
    (hx : 2 ≤ rootScale L)
    (radius : 8 * √(2 * optimizer r) ≤ rootScale L)
    (wide : 4 * optimizer r / (√(2 * optimizer r) / 2) ≤ rootScale L)
    (low : 2 * optimizer r / q ≤ rootScale L)
    (tall : 8 * (m * optimizer r) / (1 / m * √(2 * optimizer r)) ≤ rootScale L)
    (large : 3 * (g * (stride / (m : ℝ))) /
      (ρ * (2 * (1 - r) / optimizer r ^ 2) * optimizer r) ≤ rootScale L)
    (big : 8 * ((2 * g * stride + 1 : ℕ) : ℝ) /
      (10 * (2 * (1 - r) / optimizer r ^ 2 + 1) / m) ≤ rootScale L)
    (flux : ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle →
      (∫⁻ y, lineFlux (TransportDirection.vertical.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) y) ≤ ENNReal.ofReal
        (10 * (2 * (1 - r) / optimizer r ^ 2 + 1) / m * (rootScale L) ^ 24)) :
    SampledRuns P r H ε θ e q τ g stride m := by
  let x := rootScale L
  let a := optimizer r
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < 2 * (1 - r) / a ^ 2 := by have := sub_pos.mpr hu; positivity
  have pm := grid.period
  have one : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have px := zero_lt_one.trans_le one
  obtain ⟨δ,p,σ,b,positive,hp,cap,pp,cs,cb,board,step,y,l,u,z,i,j,sign,row,col,
    orient,far,wh,wv,sep,s,v,M,α,N,k,K,J,A,ρ',ξ,D,h,γ,Z,f,R,data,strip⟩ := run
  have se := cs.2.trans cb.2
  have shape := (mul_le_mul_of_nonneg_right se
    (by positivity : 0 ≤ 2 * √(2 * a) + 1)).trans acc.angle
  have period : x ^ 12 / (m * a) * (a / x ^ 12) = 1 / m := by field_simp
  obtain ⟨_,lowTilt,single,speed,angle,_⟩ := board.return_angles hu (by positivity : 0 < (m : ℝ))
    (by positivity : 0 < 1 / (m : ℝ)) hl rfl hx (se.trans acc.unit) (cq.2.trans acc.tilt)
    shape radius wide low cq.1 tall period
  refine ⟨δ,p,σ,b,positive,hp,cap,pp,cs,cb,board,step,y,l,u,z,i,j,sign,row,col,
    orient,far,wh,wv,sep,s,v,M,α,N,k,K,J,A,ρ',ξ,D,h,γ,Z,f,R,data,strip,
    ⟨_,single,by linarith only [lowTilt,sep]⟩,speed,?_⟩
  exact mesh_band grid acc hu pa ps rfl rfl (zero_le_one.trans hl) hp cap one pp
    (by linarith) cs cb time step col sep data.1 data.2.2.1 single (flux hp cap)
    board.1.2 angle large big

end SquarePacking.WastedSpace.SharpWaste.Gap
