module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Tube
public import SquarePacking.WastedSpace.SharpWaste.PackingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Producing the working intervals in an actual packing

All numerical conditions involve only parameters, the anchor,
and the integrated waste budget. The constants are uniform over
the two directions, the windows, and the packings.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Tube

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

def phaseBound (Q : Tube tile δ) (C A : ℝ) (q : ℂ) :=
  Q.phaseCost Q.anchor q +
    C * Q.budget * (3 + 2 * Real.pi * (Q.b - Q.a) * (Q.tilt A + |Q.slope|))

structure Small (Q : Tube tile δ) (ρ η κ K J C A : ℝ) (q : ℂ) : Prop extends Q.Basic where
  unit : ‖q‖ = 1
  localBudget : Q.tilt K < ρ ^ 3 / 1024
  smallCap : Q.tilt K / (ρ / 2) < δ
  tiny : 2 * rowError (Q.tilt K) ρ ≤ η / 64
  capped : 2 * rowError (Q.tilt K) ρ ≤ δ
  nearby : Q.tilt J < δ
  flat : Q.tilt J ≤ η / 64
  phase : Q.tilt A ≤ δ / 2
  price : affordable (rowError (Q.tilt K) ρ) Q.L (Q.phaseBound C A q)
    Q.D Q.slope δ ρ κ Q.floor

theorem prepare :
    ∃ K J C A : ℝ, 0 < K ∧ 0 < J ∧ 0 < C ∧ 0 < A ∧
    ∀ {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ : ℝ},
    (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
    0 < δ → δ ≤ slopeCutoffAngle → Accuracy τ ρ η κ →
    ∀ (Q : Tube tile δ) (q : ℂ), Q.Small ρ η κ K J C A q →
    ∀ u v : ℝ, Q.l + 2 ≤ u → u ≤ v → v ≤ Q.r - 3 →
    ∃ R : Work, R.first ∈ Icc (u - 1 / 4) u ∧ R.last ∈ Icc v (v + 1 / 4) ∧
      Q.Ready R ρ η κ (rowError (Q.tilt K) ρ) (Q.phaseBound C A q) := by
  obtain ⟨K,hK,sl⟩ := packing_slabs
  obtain ⟨J,hJ,ang⟩ := window_tilt
  obtain ⟨C,A,hC,hA,phase⟩ := packing_window
  refine ⟨K,J,C,A,hK,hJ,hC,hA,?_⟩
  intro ι tile δ ρ η κ τ hd hp hs acc Q q T u v hu uv hv
  have pi : δ ≤ Real.pi / 8 := hs.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  have wide (t) (ht : t ∈ Icc Q.l Q.r) : Q.F.position t Q.a + 12 ≤ Q.F.position t Q.b := by
    have h := T.room t ht
    unfold width at h
    linarith [T.wide]
  have room (t) (ht : t ∈ Icc Q.l Q.r) : Q.F.position t Q.a + 3 ≤ Q.F.position t Q.b :=
    by linarith [wide t ht]
  obtain ⟨S,slabs,runs⟩ := sl tile hd hp pi Q.d Q.F T.order T.anchor wide acc.split
    (by linarith [acc.small,acc.narrow]) T.localBudget T.smallCap
  obtain ⟨l,hl,r,hr,left,right,_⟩ := slabs.adjust u v
  let R : Work := ⟨S,l,r⟩
  refine ⟨R,hl,hr,T.toBasic,?_,?_,?_,left,right,slabs,runs,?_,?_,T.tiny,T.capped,T.price⟩
  · change Q.l + 1 ≤ l; linarith [hl.1]
  · change r ≤ Q.r - 2; linarith [hr.2]
  · change l ≤ r; linarith [hl.2,hr.1]
  · intro p m i h
    have localTilt := (ang tile hd hp pi Q.d Q.F T.order T.time T.anchor room p m).2 i h
    exact ((min_le_iff.mp localTilt).resolve_right T.nearby.not_ge).trans T.flat
  intro t ht
  obtain ⟨q',unit,cost⟩ := phase tile hd hp hs Q.d Q.F T.order T.time T.anchor room
    T.phase t ht T.unit Q.slope
  refine ⟨q',unit,?_⟩
  unfold phaseBound phaseCost
  rw [Q.F.initial,Q.F.initial]
  exact cost

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
