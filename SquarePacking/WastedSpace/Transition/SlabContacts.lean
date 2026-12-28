module

public import SquarePacking.WastedSpace.Transition.Contacts
import Mathlib.Tactic.Linarith

/-! # Restricting both types of contact by the normal of the gap -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging Gap

/-- These are the only reserved points from which a contact with
this normal must be separated. -/
def protectedSites (r : ℝ) (A : Set Point) (d : TransportDirection) : Set Point :=
  {z ∈ A | ¬ Int.fract (d.physical.symm z).1 < r}

variable {α : Type} {n : ℕ} {L δ ρ η κ τ r : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {A : Set Point}

theorem slab_contacts [Fintype α] (hl : 0 ≤ L) (dis : Parallel Q)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (acc : Accuracy τ ρ η κ)
    (G : Family P.pinwheelCompletion η)
    (smooth : ∀ k ∈ G.keys, SmoothUse (dis.windows R) P.pinwheelCompletion k)
    (long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k)
    (g : Transverse r A G) :
    ∃ H : Contacts P r A (ρ - 4 * η),
      (∑ i, ∑ t ∈ surviving dis R η (protectedSites r A) i, (Q i).slabValue t) +
        ENNReal.ofReal (G.jumps δ) ≤ ENNReal.ofReal (H.amount δ + τ * P.waste) := by
  classical
  let U := protectedSites r A
  let S := surviving dis R η U
  let W := survivingWindows dis R η U
  let β := Σ i, ↥(S i)
  have sep : Separated W := by
    intro d i t ht u hu ne
    obtain ⟨_,_,r⟩ := ready i
    exact r.slabs.separated _
      (included_mem (mem_surviving.mp (surviving_center ht).2).1).1 _
      (included_mem (mem_surviving.mp (surviving_center hu).2).1).1 ne
  have ex (b : β) : ∃ (D : Piece ℤ η ρ κ), ∃ K, D.t = b.2.val ∧
      D.variation = (Q b.1).slabValue b.2.val ∧
        Assigned W P.pinwheelCompletion (Q b.1).d b.1 D K := by
    obtain ⟨_,_,r⟩ := ready b.1
    obtain ⟨D,K,h,v,fit⟩ := r.piece (P.pinwheelCompletion_disjoint hl hl) hp hs acc
      (dis.region _) rfl (mem_surviving.mp b.2.property).1
    refine ⟨D,K,h,v,fit.once,fit.normal,fit.low,fit.high,?_,fit.valid⟩
    intro x hx
    have u := fit.use x hx
    refine ⟨?_,u.row,u.inside⟩
    simpa only [W,survivingWindows,fit.normal,h,↓reduceIte] using b.2.property
  choose D K time value fit using ex
  have once (i : β) (_ : i ∈ Finset.univ) (j : β) (_ : j ∈ Finset.univ)
      (_ : (Q i.1).d = (Q j.1).d) (e : i.1 = j.1) (t : (D i).t = (D j).t) : i = j := by
    rw [time,time] at t
    rcases i with ⟨i,x⟩
    rcases j with ⟨j,y⟩
    dsimp only at e t
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext t)
  obtain ⟨F₀,m₀,sl⟩ := assigned_family Finset.univ D K (fun i => (Q i.1).d) Sigma.fst
    sep once (fun i _ => fit i)
  obtain ⟨F,sub,m,wide⟩ := wide_matching Finset.univ D F₀ m₀
  have use (k) (hk : k ∈ F.keys) : ∃ i t,
      SlabUse (dis.windows R) P.pinwheelCompletion k i t ∧ k.normal = (Q i).d ∧ t ∈ S i := by
    obtain ⟨i,t,u⟩ := sl _ (sub hk)
    obtain ⟨dir,mem⟩ := surviving_center u.chosen
    exact ⟨i,t,⟨(included_mem (mem_surviving.mp mem).1).1,u.row,u.inside⟩,dir,mem⟩
  have across : Transverse r A F := by
    intro k hk p ha pay
    obtain ⟨i,t,u,dir,mem⟩ := use k hk
    by_contra h
    apply (mem_surviving.mp mem).2
    refine ⟨k,_,_,p,u,dir,F.valid _ hk,pay,ha,?_⟩
    rwa [← dir]
  obtain ⟨H,bound⟩ := matched_charges hl (dis.windows R) F G (fun k hk => by
    obtain ⟨i,t,u,_⟩ := use k hk
    exact ⟨i,t,u⟩) smooth _ D m acc δ wide long across g
  simp_rw [value] at bound
  rw [Fintype.sum_sigma] at bound
  exact ⟨H,(add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ =>
    (Finset.sum_coe_sort (S i) (Q i).slabValue).symm)) le_rfl).trans bound⟩

end SquarePacking.WastedSpace.Transition
