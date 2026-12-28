module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WindowCharge
public import SquarePacking.WastedSpace.SharpWaste.Gap.Removal
import Mathlib.Tactic.Linarith

/-! # Assigning the surviving split slabs on the actual windows
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging

variable {α : Type*} {n : ℕ} {L δ ρ η κ τ : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {A : Set Point}
    {U : TransportDirection → Set Point}

open Classical in
def surviving (dis : Parallel Q) (R : α → Work) (η : ℝ)
    (U : TransportDirection → Set Point) (i : α) :=
  (R i).kept.filter fun t => ¬ touched (dis.windows R) i (Q i) η t (U (Q i).d)

theorem mem_surviving {dis : Parallel Q} {i : α} {t : ℝ} :
    t ∈ surviving dis R η U i ↔
      t ∈ (R i).kept ∧ ¬ touched (dis.windows R) i (Q i) η t (U (Q i).d) := by
  classical
  exact Finset.mem_filter

/- The auxiliary family changes the allowed centers only. The regions,
contact locations and actual working intervals are unchanged. -/
open Classical in
def survivingWindows (dis : Parallel Q) (R : α → Work) (η : ℝ)
    (U : TransportDirection → Set Point) :
    Windows α where
  region := (dis.windows R).region
  centers d i := if (Q i).d = d then surviving dis R η U i else ∅
  unique := (dis.windows R).unique

theorem surviving_center {dis : Parallel Q} {d : TransportDirection} {i : α} {t : ℝ}
    (h : t ∈ (survivingWindows dis R η U).centers d i) :
    d = (Q i).d ∧ t ∈ surviving dis R η U i := by
  classical
  change t ∈ (if (Q i).d = d then surviving dis R η U i else ∅) at h
  split at h
  · rename_i e
    exact ⟨e.symm,h⟩
  contradiction

/-- Keep the identity of every paid slab through the matching. In
particular a surviving contact cannot have a gap meeting A. -/
theorem reserved_slabs [Fintype α] (hl : 0 ≤ L) (dis : Parallel Q)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (acc : Accuracy τ ρ η κ)
    (G : Family P.pinwheelCompletion η)
    (smooth : ∀ k ∈ G.keys, SmoothUse (dis.windows R) P.pinwheelCompletion k)
    (long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k)
    (ma : MeasurableSet A) (empty : A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ)
    (cover : GapCover P.pinwheelCompletion η A U)
    (miss : Disjoint A G.holes) :
    (∑ i, ∑ t ∈ surviving dis R η U i, (Q i).slabValue t) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * (P.waste - (volume A).toReal)) := by
  classical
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
  obtain ⟨F,m,sl⟩ := assigned_family Finset.univ D K (fun i => (Q i.1).d) Sigma.fst
    sep once (fun i _ => fit i)
  have use (k) (hk : k ∈ F.keys) : ∃ i t,
      SlabUse (dis.windows R) P.pinwheelCompletion k i t ∧ k.normal = (Q i).d ∧ t ∈ S i := by
    obtain ⟨i,t,u⟩ := sl _ hk
    obtain ⟨dir,mem⟩ := surviving_center u.chosen
    exact ⟨i,t,⟨(included_mem (mem_surviving.mp mem).1).1,u.row,u.inside⟩,dir,mem⟩
  have clean : Disjoint A F.holes := by
    rw [Set.disjoint_left]
    intro p hp' paid
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp paid
    obtain ⟨i,t,u,dir,mem⟩ := use k hk
    exact (mem_surviving.mp mem).2 ⟨k,_,_,p,u,dir,F.valid _ hk,h,
      dir ▸ cover k _ _ p (F.valid _ hk) h hp'⟩
  have bound := restricted_charge hl (dis.windows R) F G (fun k hk => by
    obtain ⟨i,t,u,_⟩ := use k hk
    exact ⟨i,t,u⟩) smooth _ D m acc δ long A ma empty (disjoint_union_right.mpr ⟨clean,miss⟩)
  simp_rw [value] at bound
  rw [Fintype.sum_sigma] at bound
  exact (add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ =>
    (Finset.sum_coe_sort (S i) (Q i).slabValue).symm)) le_rfl).trans bound

end SquarePacking.WastedSpace.SharpWaste.Gap
