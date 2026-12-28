module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CoveredPhase
import Mathlib.Tactic.Linarith

/-! # The same covering keeps whole trajectories on the board -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {w : Point → ℝ} {s r : ℝ} {G : TransverseFlow w r}
    {n : ℕ} {L δ σ γ K : ℝ} {P : Packing (Fin n) L L}
    {F : TransverseFlow (returnVelocity P δ) s}
    {c d : ℕ → ℝ} {X : ℕ → Set ℝ} {I : Finset ℕ}

theorem FlightCover.inside (cover : FlightCover F G L γ K I c d X)
    (pair : TransversePair F G) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ σ γ) (i : ℕ) (hi : i ∈ I) (z : ℝ)
    (mem : leafX F G (c i) z ∈ X i) (t : ℝ)
    (ht : t ∈ uIcc (leafTime F G (c i) z) (leafTime F G (d i) z)) :
    F.sectionPath z t ∈ rect L L := by
  obtain ⟨J,step,a,b,l,u,m,Y,_,sub,time,room,wide,board,_,_,inner,start,stop⟩ := cover
  obtain ⟨j,hj,eq,hx⟩ := sub i hi _ mem
  have h₁ := start j hj _ hx
  have h₂ := stop j hj _ hx
  rw [eq] at h₁
  simp only [eq,carryX,Function.comp_apply,pair.leaf_label] at h₂
  have between : t ∈ Icc (l j) (u j) := uIcc_subset_Icc h₁ h₂ ht
  let V := rebase F (l j)
  have speed (p) : |returnVelocity P δ p| ≤ 4 * |γ| := by
    simpa only [returnVelocity,TransportDirection.sectionVelocity,abs_neg] using
      shape.slow hl hs δ (.inl rfl) p
  have fit := return_margin V speed (left_mem_Icc.mpr (by linarith [time j hj] : l j ≤ u j))
    (room j hj) (wide j hj)
  have labels : crossingLabel G V (c i) (leafX F G (c i) z) ∈ Icc (a j) (b j) :=
    fit.2.2.2 _ (inner j hj hx) _ h₁
  rw [show V = rebase F (l j) from rfl,rebase_crossing,pair.leaf_label] at labels
  apply board j hj
  apply fit.2.2.1
  refine ⟨between,?_⟩
  have span := (V.strictMono_position t).monotone.mapsTo_Icc labels
  rw [show V = rebase F (l j) from rfl,rebase_position] at span
  exact span

theorem FlightCover.ends (cover : FlightCover F G L γ K I c d X)
    (pair : TransversePair F G) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ σ γ) (i : ℕ) (hi : i ∈ I) :
    X i ⊆ Icc 0 L ∧ carryX F G (c i) (d i) '' X i ⊆ Icc 0 L := by
  have on (x) (hx : x ∈ X i) :=
    cover.inside pair hl hs shape i hi (crossingLabel G F (c i) x)
      (by rwa [pair.leaf_inverse])
  constructor
  · intro x hx
    have a := on x hx _ left_mem_uIcc
    rw [pair.path_on_leaf,pair.leaf_inverse] at a
    exact a.1
  rintro _ ⟨x,hx,rfl⟩
  have a := on x hx _ right_mem_uIcc
  rw [pair.path_on_leaf] at a
  exact a.1

end SquarePacking.WastedSpace.SharpWaste.Gap
