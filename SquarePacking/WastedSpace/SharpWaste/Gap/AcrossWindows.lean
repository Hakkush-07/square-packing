module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossStarts
public import SquarePacking.WastedSpace.SharpWaste.Gap.GapWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paths and endpoint charges for the windows retained across gaps -/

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

open scoped Interval

variable {β m w pad radius W err : ℝ} {k' : ℕ}

theorem across_interior (hy : y ∈ Icc 0 L) (nm : 0 ≤ m) (nw : 0 ≤ w) (pad : ℝ) (i : ℕ) :
    windowPoints w (Msh.across pad m w i) ⊆ Interior (f false).flow L (velocity a x)
      pad (Msh.labelsAt i) (Msh.labelsAt (i + 1)) := by
  rintro _ ⟨z,hz,u,⟨lo,hi⟩,rfl⟩
  have pos := Msh.return_domain hy nm nw _ _ (Msh.across_sub hy nm nw _ _ hz)
  have out := (away_from_strips (y := y) (l := w) (e := edge (f false).flow
    (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + 1))) pos
      (fun h => hz.2 (.inl (.inl (.inl h))))).1
  exact ⟨by linarith [out.1],by linarith [out.2]⟩

theorem across_path (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nm : 0 ≤ m) (nw : 0 ≤ w) (i : ℕ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    ∀ z, leafX F G (c i) z ∈ windowPoints w (Msh.across pad m w i) →
      ∀ t ∈ uIcc (leafTime F G (c i) z) (leafTime F G (c (i + 1)) z),
        F.sectionPath z t ∈ rect L L ∧ F.position t z ∈ insideSpan L y side := by
  rintro F G c z ⟨u,hu,t,ht,hz⟩
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have sub : (Msh.intervals i).run side ⊆ spanInterval L y side := by
    cases side
    · rw [spanInterval,uIcc_of_ge (remote_order hy).1]
      exact (Msh.intervals i).below.trans (Icc_subset_Icc (by norm_num [remote]) le_rfl)
    rw [spanInterval,uIcc_of_le (remote_order hy).2]
    exact (Msh.intervals i).above.trans (Icc_subset_Icc le_rfl (by simp [remote]))
  have core := Msh.across_sub hy nm nw _ _ hu
  have pos := Msh.return_domain hy nm nw _ _ core
  obtain ⟨outer,mid⟩ := away_from_strips (y := y) (l := w) (e := edge G (velocity a x)
    pad (c i) (c (i + 1))) pos (fun h => hu.2 (.inl (.inl (.inl h))))
  have path := Msh.interior_path (i := i) (j := i + 1) hy hl hs shape ready.size.speed ready.small
    (by rw [eq]; exact ready.tilt) (zero_le_one.trans ready.size.tall)
    (sub hu.1.1.1) (sub (core.1 ⟨by linarith,by linarith⟩)) outer mid ht
  dsimp only at path
  rw [hz,pair.leaf_label] at path
  exact path

/-- Each endpoint family is charged to a disjoint collection of exits.
There is no requirement that the gap ends lie in the low phase. -/
theorem across_ends (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (nm : 0 ≤ m) (nw : 0 ≤ w) (pad : ℝ)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p) (small : p ≤ π)
    (tilt : √(2 * a) / 2 ≤ p * x ^ 6) (pg : 0 < g) (pb : 0 < b) (sb : b ≤ 1)
    (flux : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24)) :
    let X := fun i => windowPoints w (Msh.across pad m w i)
    let T := fun i => carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + 1))
    (∑ i ∈ Msh.gaps, (volume (X i) + volume (T i '' X i))) ≤
      ENNReal.ofReal (8 * 1 * (128 * S + 1) * x ^ 24) := by
  intro X T
  have sub : Msh.gaps.image (· + 1) ⊆ Msh.nodes.wholeStarts := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Msh.nodes.after_gap hj
  have first := Msh.exit_sum pair px pa ps pp small tilt pg pb sb flux
    (j := 1 + g) (.inr ⟨Finset.Subset.refl _,le_rfl⟩)
  have last := Msh.exit_sum pair px pa ps pp small tilt pg pb sb flux (.inl ⟨sub,rfl⟩)
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)] at last
  have ends := Msh.across_points pair hy nm nw pad
  rw [Finset.sum_add_distrib]
  apply (add_le_add ((Finset.sum_le_sum fun i _ => measure_mono (ends i).1).trans first)
    ((Finset.sum_le_sum fun i _ => measure_mono (ends i).2).trans last)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [show 0 ≤ (128 * S + 1) * x ^ 24 by positivity]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
