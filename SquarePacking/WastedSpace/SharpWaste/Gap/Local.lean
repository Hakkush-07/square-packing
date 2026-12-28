module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Reserve
public import SquarePacking.WastedSpace.SharpWaste.Charging.Assigned
public import SquarePacking.WastedSpace.SharpWaste.Charging.SmoothPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restricting smooth charges without moving a contact
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {ι α : Type*} {tile : ι → UnitSquare} {η ρ : ℝ}

/-- No payment for a smooth site can reach further than two units from it. -/
theorem payment_distance {k : Contact ι} {c w : ℝ} {p z : Point}
    (valid : k.Valid tile η c w) (site : k.nearFace tile p) (paid : z ∈ k.gap tile c w) :
    dist p z ≤ 2 := by
  have h := Contact.near_of_gap valid paid (p := z) (by simp)
  let f := k.normal.physical.symm
  let q := (k.low tile).center
  have x (u) (hu : k.nearFace tile u) : |(f u).1 - q.1| ≤ 1 := hu.1
  have y (u) (hu : k.nearFace tile u) : |(f u).2 - q.2 - 1 / 2| ≤ 3 / 200 := hu.2
  rw [← f.isometry.dist_eq p z,dist_eq_norm_sub,Prod.norm_def,max_le_iff]
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  constructor
  · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (x _ site),abs_le.mp (x _ h)])
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (y _ site),abs_le.mp (y _ h)])

def away (A : Set Point) (z : Point) := ∀ p ∈ A, 2 < dist z p

/-- Restrict where smooth demand is tested. Slab centers are unchanged. -/
def sitesByNormal (W : Windows α) (B : TransportDirection → Set Point) : Windows α where
  region d i := {p ∈ W.region d i | away (B d) (d.physical p)}
  centers := W.centers
  unique := fun d i j p hi hj => W.unique d i j p hi.1 hj.1

def restrictSites (W : Windows α) (A : Set Point) := sitesByNormal W (fun _ => A)

/-- A payment can only touch the reserve inside the region for its own normal.
The two regions need not cover points lying in no trimmed contact gap. -/
def GapCover (tile : ι → UnitSquare) (η : ℝ) (A : Set Point)
    (B : TransportDirection → Set Point) :=
  ∀ (k : Contact ι) (c w : ℝ) (p : Point), k.Valid tile η c w → p ∈ k.gap tile c w →
    p ∈ A → p ∈ B k.normal

theorem restrict_active {W : Windows α} {d : TransportDirection} {A : Set Point} {p : Point}
    (h : Active W tile d p ρ η) (out : away A (d.physical p)) :
    Active (restrictSites W A) tile d p ρ η := by
  obtain ⟨i,inside,free⟩ := h.site
  exact ⟨⟨i,⟨inside,out⟩,free⟩,h.tilt,h.extreme⟩

/-- Contact keys can be discarded before applying the smooth price
estimate. Every visibility obligation at a retained site is preserved. -/
theorem restrict_by_normal {W : Windows α} (G : Family tile η) {A : Set Point}
    {B : TransportDirection → Set Point} (cover : GapCover tile η A B)
    (full : Complete W G ρ) :
    ∃ H : Family tile η, Complete (sitesByNormal W B) H ρ ∧
      H.keys ⊆ G.keys ∧ H.mid = G.mid ∧ H.width = G.width ∧
      (∀ k ∈ H.keys, SmoothUse W tile k) ∧ Disjoint A H.holes := by
  classical
  let H : Family tile η := {
    keys := G.keys.filter (SmoothUse (sitesByNormal W B) tile)
    mid := G.mid
    width := G.width
    valid := fun k hk => G.valid k (Finset.mem_filter.mp hk).1 }
  have sub : H.keys ⊆ G.keys := Finset.filter_subset ..
  have use (k) (h : k ∈ H.keys) := (Finset.mem_filter.mp h).2
  have old {k} (u : SmoothUse (sitesByNormal W B) tile k) : SmoothUse W tile k := by
    obtain ⟨i,p,n,h,b⟩ := u
    exact ⟨i,p,n,h.1,b⟩
  refine ⟨H,⟨use,fun k hk => full.long _ (sub hk),?_⟩,sub,rfl,rfl,
    fun k hk => full.smooth _ (sub hk),?_⟩
  · intro k hk
    exact Finset.mem_filter.mpr ⟨full.all k ⟨old hk.smooth,hk.valid⟩,hk.smooth⟩
  rw [Set.disjoint_left]
  intro z hz paid
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp paid
  obtain ⟨i,p,n,inside,_⟩ := use k hk
  have far : away (B k.normal) p := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using inside.2
  exact (far z (cover k _ _ z (H.valid _ hk) h hz)).not_ge (payment_distance (H.valid _ hk) n h)

theorem restrict_smooth {W : Windows α} (G : Family tile η) (A : Set Point)
    (full : Complete W G ρ) :
    ∃ H : Family tile η, Complete (restrictSites W A) H ρ ∧
      H.keys ⊆ G.keys ∧ H.mid = G.mid ∧ H.width = G.width ∧
      (∀ k ∈ H.keys, SmoothUse W tile k) ∧ Disjoint A H.holes :=
  restrict_by_normal G (B := fun _ => A) (fun _ _ _ _ _ _ h => h) full

end SquarePacking.WastedSpace.SharpWaste.Gap
