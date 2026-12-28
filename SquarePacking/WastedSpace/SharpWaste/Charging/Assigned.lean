module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching physical contact keys across windows

A key determines its window by testing the nominal top center,
then determines the slab by separation. Only injectivity inside
one row remains local.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι α : Type*} {W : Windows α} {tile : ι → UnitSquare}
    {η ρ κ : ℝ} {d : TransportDirection} {a : α}

abbrev slabSlots (D : Piece ℤ η ρ κ) := D.rows.indices ×ˢ (Finset.univ : Finset Bool)

structure Assigned (W : Windows α) (tile : ι → UnitSquare) (d : TransportDirection) (a : α)
    (D : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact ι) : Prop where
  once : Set.InjOn K (slabSlots D)
  normal : ∀ x, (K x).normal = d
  low : ∀ x, (K x).low tile = (D.rows.tiles x.1).base
  high : ∀ x, (K x).high tile = D.neighbor x
  use : ∀ x ∈ slabSlots D, SlabUse W tile (K x) a D.t
  valid : ∀ x ∈ slabSlots D, (K x).Valid tile η (D.mid x) (D.width x)

def Separated (W : Windows α) :=
  ∀ d a t, t ∈ W.centers d a → ∀ u ∈ W.centers d a, t ≠ u → 1 / 3 ≤ |t - u|

theorem SlabUse.unique {K : Contact ι} {b : α} {s t : ℝ}
    (sep : Separated W) (U : SlabUse W tile K a s) (V : SlabUse W tile K b t) :
    a = b ∧ s = t := by
  let q := (K.low tile).center
  have h : K.nearFace tile (K.normal.physical (q.1,q.2 + 1 / 2)) := by
    simp only [Contact.nearFace, LinearIsometryEquiv.symm_apply_apply, q]
    constructor <;> norm_num
  obtain rfl := W.unique _ _ _ _ (U.inside _ h) (V.inside _ h)
  exact ⟨rfl, by
    by_contra ne
    have bound := sep _ _ _ U.chosen _ V.chosen ne
    exact bound.not_gt (abs_lt.mpr (by
      constructor <;> linarith only [abs_le.mp U.row, abs_le.mp V.row]))⟩

theorem assigned_family {β : Type*} (S : Finset β) (D : β → Piece ℤ η ρ κ)
    (K : β → ℤ × Bool → Contact ι) (n : β → TransportDirection) (w : β → α)
    (sep : Separated W)
    (unique : ∀ i ∈ S, ∀ j ∈ S, n i = n j → w i = w j → (D i).t = (D j).t → i = j)
    (fit : ∀ i ∈ S, Assigned W tile (n i) (w i) (D i) (K i)) :
    ∃ F : Family tile η, Matched S D F ∧ ∀ k ∈ F.keys, ∃ i t, SlabUse W tile k i t := by
  classical
  let key := fun x : Σ _ : β, ℤ × Bool => K x.1 x.2
  have once : Set.InjOn key (slots S D) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
    obtain ⟨u,v⟩ := Finset.mem_sigma.mp hi
    obtain ⟨r,s⟩ := Finset.mem_sigma.mp hj
    change K i x = K j y at e
    have dx := (fit i u).normal x
    have ux := (fit i u).use x v
    rw [e] at dx ux
    obtain ⟨eq,ht⟩ := ux.unique sep ((fit j r).use y s)
    obtain rfl := unique i u j r (dx.symm.trans ((fit j r).normal y)) eq ht
    obtain rfl := (fit i u).once v s e
    rfl
  let A := (slots S D).image key
  have ex (k) (hk : k ∈ A) := Finset.mem_image.mp hk
  have get (k) : ∃ c b, ∀ x ∈ slots S D, key x = k → c = (D x.1).mid x.2 ∧
      b = (D x.1).width x.2 := by
    by_cases hk : k ∈ A
    · obtain ⟨y,hy,rfl⟩ := ex k hk
      exact ⟨(D y.1).mid y.2,(D y.1).width y.2,fun x hx e => by rw [once hx hy e]; exact ⟨rfl,rfl⟩⟩
    exact ⟨0,0,fun x hx e => False.elim (hk (e ▸ Finset.mem_image_of_mem key hx))⟩
  choose mid width hw using get
  have good (k) (hk : k ∈ A) : k.Valid tile η (mid k) (width k) := by
    obtain ⟨x,hx,rfl⟩ := ex k hk
    obtain ⟨m,u⟩ := Finset.mem_sigma.mp hx
    obtain ⟨r,s⟩ := hw _ x hx rfl
    rw [r,s]
    exact (fit _ m).valid _ u
  refine ⟨⟨A,mid,width,good⟩, ⟨key,once,?_⟩, ?_⟩
  · intro x hx
    have H := fit _ (Finset.mem_sigma.mp hx).1
    exact ⟨Finset.mem_image_of_mem key hx, H.low _, H.high _, hw _ x hx rfl⟩
  intro k hk
  obtain ⟨x,hx,rfl⟩ := ex k hk
  obtain ⟨m,u⟩ := Finset.mem_sigma.mp hx
  exact ⟨_,_,(fit _ m).use _ u⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
