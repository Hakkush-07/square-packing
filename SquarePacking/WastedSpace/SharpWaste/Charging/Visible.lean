module

public import SquarePacking.WastedSpace.SharpWaste.Charging.JumpDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting all long contacts in the working windows
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ} {G : Family tile η}
    {α : Type*} {W : Windows α} {z : α}

def Contact.midpoint (K : Contact ι) (tile : ι → UnitSquare) :=
  ((K.low tile).center.1 + (K.high tile).center.1) / 2

structure Visible (W : Windows α) (tile : ι → UnitSquare) (ρ η : ℝ) (K : Contact ι) : Prop where
  smooth : SmoothUse W tile K
  valid : K.Valid tile η (K.midpoint tile) (1 - ρ - 4 * η)

structure Complete (W : Windows α) (G : Family tile η) (ρ : ℝ) : Prop where
  smooth : ∀ k ∈ G.keys, SmoothUse W tile k
  long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k
  all : ∀ k, Visible W tile ρ η k → k ∈ G.keys

theorem visible_family (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Windows α) {R : ℝ} (bd : ∀ d z p, p ∈ W.region d z → ‖p‖ ≤ R) (ρ η : ℝ) :
    ∃ G : Family tile η, Complete W G ρ := by
  classical
  obtain ⟨A,_,mem,_⟩ := exists_finset_disk_cover tile hd 0 (2 * R + 10)
  have near (k : Contact ι) (h : Visible W tile ρ η k) : k.lower ∈ A ∧ k.upper ∈ A := by
    obtain ⟨z,p,n,inside,_⟩ := h.smooth
    let d := k.normal
    let q := d.physical.symm p
    have limit : ‖q‖ ≤ R := bd _ _ _ inside
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at limit
    have good (i) (l : |(d.sectionTile (tile i)).center.1| ≤ R + 4)
        (u : |(d.sectionTile (tile i)).center.2| ≤ R + 4) : i ∈ A := by
      rw [mem]
      have xy : ‖(tile i).center‖ ≤ R + 4 := by
        rw [← d.physical.symm.norm_map,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
        rw [transverse_center,transverse,one_mul] at l
        rw [level_center] at u
        exact ⟨l,u⟩
      let c := Complex.equivRealProdCLM.symm
      change dist (c (tile i).center) (c 0) < _
      rw [map_zero,dist_zero_right]
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at xy
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
        ((add_le_add xy.1 xy.2).trans_lt (by linarith))
    have seg := h.valid.segment
    have a := seg.safe (k.midpoint tile)
      ⟨by linarith [seg.length],by linarith [seg.length]⟩
    have dx : |q.1 - (k.low tile).center.1| ≤ 1 := n.1
    have dy : |q.2 - (k.low tile).center.2 - 1 / 2| ≤ 3 / 200 := n.2
    constructor <;> apply good
    all_goals
      simp only [Contact.low,Contact.high] at dx dy a
      unfold d
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp dx,abs_le.mp dy,abs_le.mp limit.1,abs_le.mp limit.2,
        abs_le.mp a.xa,abs_le.mp a.xb,abs_le.mp a.pitch,a.pos,a.small]
  let keys := (A ×ˢ A).image (fun ij => Contact.mk .vertical ij.1 ij.2) ∪
    (A ×ˢ A).image (fun ij => Contact.mk .horizontal ij.1 ij.2)
  let S := keys.filter (Visible W tile ρ η)
  have ok (k) (m : k ∈ S) : Visible W tile ρ η k := (Finset.mem_filter.mp m).2
  refine ⟨⟨S,fun k => k.midpoint tile,fun _ => 1 - ρ - 4 * η,fun k m => (ok k m).valid⟩,
    fun k m => (ok k m).smooth,fun _ _ => le_rfl,?_⟩
  rintro ⟨d,i,j⟩ h
  refine Finset.mem_filter.mpr ⟨?_,h⟩
  have ij : (i, j) ∈ A ×ˢ A := Finset.mem_product.mpr (near _ h)
  cases d
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ij)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ij)

end SquarePacking.WastedSpace.SharpWaste.Charging
