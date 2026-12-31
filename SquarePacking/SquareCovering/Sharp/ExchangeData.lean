module

public import SquarePacking.SquareCovering.Sharp.AxisExchange
public import SquarePacking.SquareCovering.Sharp.FloorPrice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading profile hypotheses in either order -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t u : Fin n → UnitSquare} {L δ s r W T e N γ ρ η κ μ f g : ℝ}
  {d : TransportDirection} {A : AxisProfiles t L δ d}
  {V : AxisProfiles t L δ .vertical} {H : AxisProfiles u L δ .horizontal}

structure AxisProfiles.SampleReady (A : AxisProfiles t L δ d) (W T e μ : ℝ) : Prop where
  grid : OnGrid A.F A.r W A.Q
  life : OnLife A.F A.P
  interior : InteriorWork A.P
  mass : ∀ i, W ≤ 4 * (A.P i).M
  finite : A.FiniteGrid W μ
  short : ∀ i, BoundedVariationOn (shortValue A.F A.σ A.P (2*T*e) i)
    (Icc (A.P i).work.first (A.P i).work.last)

theorem AxisProfiles.Ready.sample (D : A.Ready W T e N γ ρ η κ)
    (fin : A.FiniteProfiles W T e) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) :
    A.SampleReady W T e μ :=
  ⟨D.grid,D.fit,D.interior,D.mass,D.finite fin hp hs μ,fin.short⟩

namespace Exchange

/-- Swept mass depends on the position map, independently of how the
velocity field is presented. -/
private theorem swept_eq {b b' : Point → ℝ} {F : TransverseFlow b s}
    {F' : TransverseFlow b' s} (same : F'.position = F.position)
    (m : Point → ℝ) (a b l r : ℝ) : swept F' m a b l r = swept F m a b l r := by
  unfold swept
  rw [same]

theorem floors (rel : Exchange t u L δ V H) :
    (V.Proportional W f ∧ (∀ i, (V.P i).floor = g)) ↔
    (H.Proportional W f ∧ (∀ i, (H.P i).floor = g)) := by
  cases rel with
  | @mk s r F G I σ Q P eq hp hs =>
    have den : density u L 200 ∘ TransportDirection.horizontal.physical =
        density t L 200 ∘ TransportDirection.vertical.physical := by
      funext p
      change density u L 200 p.swap = density t L 200 p
      rw [eq,reflect_density,Prod.swap_swap]
    simp only [AxisProfiles.Proportional, den, swept_eq (reflected_position eq hp hs F)]

theorem sample (rel : Exchange t u L δ V H) :
    V.SampleReady W T e μ ↔ H.SampleReady W T e μ := by
  cases rel with
  | @mk s r F G I σ Q P eq hp hs =>
    let H' := reflectedFlow eq hp hs F
    have fit (q : WindowProfile) (a b l u : ℝ) :
        q.Fits F a b l u ↔ q.Fits H' a b l u := by
      constructor <;> intro p <;> exact ⟨p.order,p.weight,p.room,p.nonneg,
        p.first,p.last,p.time,p.left,p.right,p.slabs⟩
    have long : OnGrid F r W Q ↔ OnGrid H' r W Q :=
      forall_congr' fun i => and_congr (fit ..) Iff.rfl
    have short : OnLife F P ↔ OnLife H' P := forall_congr' fun i => fit ..
    have finite : (AxisProfiles.mk s r F G I σ Q P).FiniteGrid W μ ↔
        (AxisProfiles.mk s r H' G I (-σ) Q P).FiniteGrid W μ := by
      simp only [H',AxisProfiles.FiniteGrid,AxisProfiles.upperVar,WindowProfile.low,clip eq hp hs]
    have bv (i : ↥I) : shortValue H' (-σ) P (2*T*e) i = shortValue F σ P (2*T*e) i :=
      valEq eq hp hs _ _ _ _
    constructor
    · intro a
      refine ⟨long.mp a.grid,short.mp a.life,a.interior,a.mass,finite.mp a.finite,fun i => ?_⟩
      change BoundedVariationOn (shortValue H' (-σ) P (2*T*e) i) _
      rw [bv]
      exact a.short i
    intro a
    refine ⟨long.mpr a.grid,short.mpr a.life,a.interior,a.mass,finite.mpr a.finite,fun i => ?_⟩
    change BoundedVariationOn (shortValue F σ P (2*T*e) i) _
    rw [← bv]
    exact a.short i

end Exchange

end SquarePacking.SquareCovering.Sharp
