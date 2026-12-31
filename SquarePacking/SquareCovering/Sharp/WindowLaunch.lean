module

public import SquarePacking.SquareCovering.Sharp.OverlapBudget
public import SquarePacking.WastedSpace.SharpWaste.Charging.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a tapered profile and the two interior endpoints -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K s r W T e N γ J H : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {G : Finset ℤ} {S I : Finset Life} {Y : Batch e N} {σ : ↥I → ℝ}
    {P : ↥I → WindowProfile} {Q : ↥G → WindowProfile} {ν : ↥I → Measure ℝ}
variable {a b l v h σ₀ c₀ : ℝ} {φ : ℝ → ℝ → ℝ} {U : WindowProfile}

def WindowProfile.tube (U : WindowProfile)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a b l r σ : ℝ)
    (φ : ℝ → ℝ) : CoverTube t L δ where
  d := d
  anchor := s
  F := F
  a := a
  b := b
  l := l
  r := r
  w := U.w
  D := U.D
  M := U.M
  L := L
  slope := σ
  floor := U.floor
  transform := φ

def Funded (Q : CoverTube t L δ) (R : Work) (ρ η κ : ℝ) :=
  ∃ B J H, Prepared Q R ρ η κ B J H

theorem Funded.fits {ψ : ℝ → ℝ}
    (paid : Funded (U.tube F a b l r σ₀ ψ) U.work ρ η κ) : U.Fits F a b l r := by
  obtain ⟨_,_,_,D⟩ := paid
  have f : U.work.first ∈ Icc (l + 1) (l + 2) := D.first
  have g : U.work.last ∈ Icc (r - 3) (r - 2) := D.last
  exact ⟨D.order, D.weight.toSectionWeight, D.room, D.floor, ⟨by linarith [f.1], f.2⟩,
    ⟨g.1,by linarith [g.2]⟩,D.timeOrder,D.left,D.right,_,_,D.slabs⟩

/-- The row error and the floor test use integrated units. -/
def rowChecks (δ γ ρ η κ K E Z h σ c₀ H : ℝ) :=
  let A := 8 * Z + (392 * kernelVariation * K + 72 * K + 256 / ρ) * E
  let B := rowError A ρ
  E < (η / 32) * (η / 32) ∧
  2 * Z + angleFactor K * E < δ ∧ 2 * Z + angleFactor K * E ≤ η / 64 ∧
  A < ρ ^ 3 / 1024 ∧ A / (ρ / 2) < δ ∧ 2 * B ≤ δ ∧ 2 * B ≤ η / 64 ∧
  affordable B (3 / (γ * h)) H (h - γ * h) σ δ ρ κ c₀

/-- All tests for taking a mean on a moving interval. The scalar bounds
use the nominal width h, the taper width γ h and one anchor v. -/
structure Launch (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (a b l r h γ v σ c₀ H K ρ η κ : ℝ) : Prop where
  order : a ≤ b
  time : l + 5 ≤ r
  wide : 10 ≤ γ * h
  size : ∀ u ∈ Icc l r, |F.position u b - F.position u a - h| ≤ γ * h
  floor : 0 ≤ c₀
  slow : ∀ u ∈ Icc l r, (F.position u b - F.position u a) * |σ| ≤ 1 / 8
  phase : ∀ u ∈ Icc l r, ∃ q : ℂ, ‖q‖ = 1 ∧
    (∫ x in Icc (F.position u a) (F.position u b),
      sectionError (tracePhase t L d u) q (-d.sign * σ) x) ≤ H
  anchor : v ∈ Icc l r
  tests :
    let E := swept F (density t L 200 ∘ d.physical) a b l r
    let Z := sectionTilt t L δ d (F.position v a) (F.position v b) v
    rowChecks δ γ ρ η κ K E Z h σ c₀ H

theorem launch (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ctl : Control t L (fun p => K * density t L 12 p)) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    (pg : 0 < γ) (sg : γ ≤ 1 / 10) (ph : 0 < h)
    (D : Launch F a b l r h γ v σ₀ c₀ H K ρ η κ)
    (contract : ∀ M x y, |φ M x - φ M y| ≤ |x - y|) :
    ∃ U : WindowProfile, (1 - 5 * γ) * h ≤ U.M ∧ U.floor = c₀ ∧
      Funded (U.tube F a b l r σ₀ (φ U.M)) U.work ρ η κ := by
  obtain ⟨M,pad,mass,_,big⟩ := tapered_weight ph pg sg D.wide
  let D₀ := h - γ * h
  let U : WindowProfile := ⟨taper D₀ (γ * h),D₀,M,c₀,⟨∅,0,0⟩⟩
  let Q := U.tube F a b l r σ₀ (φ M)
  have win : CoverWindow Q (3 / (γ * h)) H := by
    refine ⟨D.order,D.time,pad,big,?_,D.floor,contract _,D.slow,D.phase⟩
    intro u hu
    change h - γ * h ≤ F.position u b - F.position u a
    linarith [(abs_le.mp (D.size u hu)).1]
  obtain ⟨m,cap,flat,small,fee,capped,tiny,ok⟩ := D.tests
  obtain ⟨R,ready⟩ := prepare_window c hl hk ctl hp hs C win (v := v)
    ⟨D.anchor,m,cap,flat,small,fee,capped,tiny,ok⟩
  exact ⟨{ U with work := R },mass,rfl,_,_,_,ready⟩

end SquarePacking.SquareCovering.Sharp
