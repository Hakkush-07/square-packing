module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ArrivalBudget
public import SquarePacking.WastedSpace.SharpWaste.Gap.CoarseChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The clipped balance including the starting phase of returns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

variable {β radius err W pad width clip w : ℝ} {k' : ℕ} {U : Set ℝ}

/-- The term on the left includes the starts selected by swept_paid. -/
def sweptValue (β clip pad w : ℝ) (i j : ℕ) :=
  clippedValue (Msh.character β i) clip w (Msh.anchors i w \ Msh.survivors pad w i j)

/-- Charge a returning window at its original size on its original section. -/
def returnValue (β clip pad w : ℝ) (i j : ℕ) :=
  clippedValue (Msh.character β i) clip w (Msh.returning pad w i j)

def windowVariation (pad w : ℝ) (i j : ℕ) (q' : Point → ℝ) :=
  ∫⁻ z in Msh.endOff pad w i j, meanTurn (physicalTurns (f true).flow
    (f false).flow q' (Msh.labelsAt i) (Msh.labelsAt j)) (offsetPairs w) z

theorem swept_identity (pad w : ℝ) (i j : ℕ) :
    Msh.anchors i w \ Msh.endOff pad w i j = Msh.anchors i w \ Msh.survivors pad w i j := by
  ext z
  exact ⟨fun h => ⟨h.1,fun hit => h.2 (Msh.survivors_endOff hit)⟩,
    fun h => ⟨h.1,fun hit => h.2 ⟨⟨⟨h.1,hit.1.1.2⟩,hit.1.2⟩,hit.2⟩⟩⟩

/-- All eligible windows at the next section are accounted for. The
boundary term is independent of the number of inner ticks in a block. -/
theorem return_balance (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d) (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (band : u - l ≤ (S + 1) * x ^ 24)
    (off : Msh.OffReadings (4 * a / x ^ 12))
    (cap : clip ∈ Icc (0 : ℝ) 1) (pw : 0 < w)
    {N' : ℕ} {j : ℕ → ℕ}
    (order : Monotone j) (strict : StrictMonoOn j (Iic N')) (last : j N' ≤ Msh.nodes.m)
    {q' : ℕ → Point → ℝ}
    (model : ∀ i ∈ Finset.range N', Prediction P δ (4 * a / x ^ 12) β (q' i)) :
    (∑ i ∈ Finset.range N', Msh.sweptValue β clip pad w (j i) (j (i+1))) ≤
      ENNReal.ofReal clip * ENNReal.ofReal (η * x ^ 24) +
      (ENNReal.ofReal clip * ENNReal.ofReal (9 * err * x ^ 24 + 4 * N' * w) +
        ∑ i ∈ Finset.range N', Msh.returnValue β clip pad w (j i) (j (i+1))) +
      (ENNReal.ofReal (err * x ^ 24) + ENNReal.ofReal (2 * π) *
        ∑ i ∈ Finset.range N', Msh.windowVariation pad w (j i) (j (i+1)) (q' i)) := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt ∘ j
  let X := fun i => Interior G L (velocity a x) pad (c i) (c (i+1))
  let V := fun i => Msh.endOff pad w (j i) (j (i+1))
  let ret := fun i => Msh.returning pad w (j i) (j (i+1))
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  obtain ⟨cover,edges⟩ := Msh.grid_paths ready hl hs eq shape pk pd hy board test step band
    order strict last
  have sub (i) (_ : i ∈ Finset.range N') : V i ⊆ Msh.anchors (j i) w ∪ ret i := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun out => ⟨hz,fun h => out h.1.1.1⟩
  have padded (i) (_ : i ∈ Finset.range N') (z) (hz : z ∈ V i) (t) (ht : t ∈ Icc 0 w) :
      z + t ∈ X i := by
    have mem := hz.1.1.2
    exact ⟨mem.1.le.trans (le_add_of_nonneg_right ht.1),
      (add_le_add_right ht.2 z).trans (le_sub_iff_add_le.mp mem.2.le)⟩
  have balance := Msh.physical_balance eq shape hl hs off cap.1 pw order last
    (fun _ _ => Msh.endOff_measurable pair pw.le _ _ _) (fun _ _ => measurableSet_Icc)
    sub padded cover model (fun _ => ∅)
  have cost := Msh.missed_sum ready hl hs eq shape hy pw.le pk pd order strict last off edges
  have empty (D : ℝ → ℂ) : clippedValue D clip w ∅ = 0 := by simp [clippedValue]
  simp only [empty,add_zero,union_empty,Msh.swept_identity,Finset.sum_add_distrib,
    ← Finset.mul_sum] at balance
  exact balance.trans (add_le_add (add_le_add le_rfl (add_le_add
    (mul_le_mul_right cost _) le_rfl)) (add_le_add
      (ready.transport clip cap.2 _ (Msh.selected_count pk pd strict last)) le_rfl))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
