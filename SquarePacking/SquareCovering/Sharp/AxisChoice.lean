module

public import SquarePacking.SquareCovering.Sharp.LaunchScale
public import SquarePacking.SquareCovering.Sharp.ExchangeData
public import SquarePacking.SquareCovering.Sharp.ShortAccount
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous preparation of vertical and horizontal samples -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t u : Fin n → UnitSquare} {L x δ s r W T e N γ ρ η κ μ f g : ℝ}
  {d : TransportDirection} {A : AxisProfiles t L δ d}
  {V : AxisProfiles t L δ .vertical} {H : AxisProfiles u L δ .horizontal}

def widthLoss (x E : ℝ) := 2 * gridLoss x E

def sectionCharge (x E T : ℝ) :=
  (widthLoss x E + 2 * (3 * x ^ 8 + 2 * (transportFactor * E))) * (2 * T * (1 / x ^ 24))

structure AxisProfiles.Located (A : AxisProfiles t L δ d) (x B f : ℝ) : Prop where
  start : A.s ≤ -(x ^ 25 + 11)
  stop : L + (x ^ 25 + 11) ≤ A.r
  grid : RetainedGrid A.F A.r x B A.G
  cover : GridCover A.F A.r (x ^ 8) (widthLoss x (n - L ^ 2 : ℝ)) A.G
  floor : A.Proportional (x ^ 8) f

def AccountAt (V : AxisProfiles t L δ .vertical) (x α T N β θ C R : ℝ)
    (ν : ↥V.I → Measure ℝ) :=
  let e := 1 / x ^ 24
  let E := (n - L ^ 2 : ℝ)
  ShortAccount V.F V.σ V.P ν (T * e) α e (θ * (β * e)) (sectionCharge x E T)
    (fieldLoss C (x ^ 8) E T e N R)

structure AxisChoice (V : AxisProfiles t L δ .vertical) (H : AxisProfiles u L δ .horizontal)
    (x B f α T N β θ C R : ℝ) (test : ℝ → Prop) : Prop where
  same : Exchange t u L δ V H
  vert : V.Located x B f
  horiz : H.Located x B f
  pass : test H.s
  account : ∀ μ, V.SampleReady (x ^ 8) T (1 / x ^ 24) μ → ∃ ν, AccountAt V x α T N β θ C R ν

theorem AxisChoice.build {α β θ B C R : ℝ} {test : ℝ → Prop}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {G : Finset ℤ} {I : Finset Life} {σ : ↥I → ℝ}
    (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (start : s ≤ -(x ^ 25 + 11)) (stop : L + (x ^ 25 + 11) ≤ r)
    (grid : RetainedGrid F r x B G) (cover : GridCover F r (x ^ 8) (widthLoss x (n - L ^ 2 : ℝ)) G)
    (paired : RetainedGrid (reflectedFlow eq hp hs F) r x B G) (pass : test s)
    (side : Bool)
    (launch : ∃ (Q : ↥G → WindowProfile) (P : ↥I → WindowProfile),
      let v := AxisProfiles.mk s r F G I σ Q P
      let h := AxisProfiles.mk s r (reflectedFlow eq hp hs F) G I (-σ) Q P
      (if side then v.Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ
        else h.Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ) ∧
        v.Proportional (x ^ 8) f ∧ ∀ i, (P i).floor = g)
    (account : ∀ (Q : ↥G → WindowProfile) (P : ↥I → WindowProfile),
      let v := AxisProfiles.mk s r F G I σ Q P
      (∀ i, (P i).floor = g) → ∀ μ, v.SampleReady (x ^ 8) T (1 / x ^ 24) μ →
        ∃ ν, AccountAt v x α T N β θ C R ν) :
    ∃ (v : AxisProfiles t L δ .vertical) (h : AxisProfiles u L δ .horizontal),
      AxisChoice v h x B f α T N β θ C R test ∧
      (if side then v.Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ
        else h.Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ) := by
  obtain ⟨Q, P, ready, prop, short⟩ := launch
  let v := AxisProfiles.mk s r F G I σ Q P
  let h := AxisProfiles.mk s r (reflectedFlow eq hp hs F) G I (-σ) Q P
  have same : Exchange t u L δ v h := .mk eq hp hs
  have floor := (same.floors (W := x ^ 8) (f := f) (g := g)).mp ⟨prop, short⟩
  have cover' : GridCover (reflectedFlow eq hp hs F) r (x ^ 8) (widthLoss x (n - L ^ 2 : ℝ)) G := by
    simpa only [GridCover, reflected_label] using cover
  exact ⟨v, h, ⟨same, ⟨start, stop, grid, cover, prop⟩, ⟨start, stop, paired, cover', floor.1⟩,
    pass, account Q P short⟩, ready⟩

end SquarePacking.SquareCovering.Sharp
