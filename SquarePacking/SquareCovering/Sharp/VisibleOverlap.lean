module

public import SquarePacking.SquareCovering.Sharp.ContactLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting all isolated long contacts outside the slab interiors -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ e M x y : ℝ}
    {d : TransportDirection} {p : Point} {i j : BoardIndex n} {α : Type*}
    {W : Windows α} {G : Family (complete t L) η}

structure LongContacts (W : Windows α) (G : Family (complete t L) η) (ρ : ℝ) : Prop where
  clean : PrivateStrips G
  smooth : ∀ k ∈ G.keys, SmoothUse W (complete t L) k
  long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k
  all : ∀ k, Visible W (complete t L) ρ η k → Isolated (complete t L) η k → k ∈ G.keys

theorem long_contacts (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (W : Windows α) {R : ℝ} (bd : ∀ d i p, p ∈ W.region d i → ‖p‖ ≤ R) (ρ η : ℝ) :
    ∃ G : Family (complete t L) η, LongContacts W G ρ := by
  classical
  let tile := complete t L
  obtain ⟨A,_,mem,_⟩ := completed_count c hl opt 0
    (by positivity : (0 : ℝ) ≤ 2 * |R| + 10)
  have near (k) (h : Visible W tile ρ η k) : k.lower ∈ A ∧ k.upper ∈ A := by
    obtain ⟨z,p,r,s,_⟩ := h.smooth
    let d := k.normal
    let q := d.physical.symm p
    have lim : ‖q‖ ≤ |R| := (bd _ _ _ s).trans (le_abs_self _)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at lim
    have good (i) (l : |(d.sectionTile (tile i)).center.1| ≤ |R| + 4)
        (u : |(d.sectionTile (tile i)).center.2| ≤ |R| + 4) : i ∈ A := by
      rw [mem]
      have xy : ‖(tile i).center‖ ≤ |R| + 4 := by
        rw [← d.physical.symm.norm_map, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
          max_le_iff]
        rw [transverse_center,transverse,one_mul] at l
        rw [level_center] at u
        exact ⟨l,u⟩
      let e := Complex.equivRealProdCLM.symm
      change dist (e (tile i).center) (e 0) < _
      rw [map_zero,dist_zero_right]
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at xy
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
        ((add_le_add xy.1 xy.2).trans_lt (by linarith))
    have seg := h.valid.segment
    have a := seg.safe (k.midpoint tile)
      ⟨by linarith [seg.length], by linarith [seg.length]⟩
    have dx : |q.1 - (k.low tile).center.1| ≤ 1 := r.1
    have dy : |q.2 - (k.low tile).center.2 - 1 / 2| ≤ 3 / 200 := r.2
    constructor <;> apply good
    all_goals
      simp only [Contact.low, Contact.high] at dx dy a
      unfold d
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp dx, abs_le.mp dy, abs_le.mp lim.1,
        abs_le.mp lim.2, abs_le.mp a.xa, abs_le.mp a.xb, abs_le.mp a.pitch, a.pos, a.small]
  let keys := (A ×ˢ A).image (fun ij => Contact.mk .vertical ij.1 ij.2) ∪
    (A ×ˢ A).image (fun ij => Contact.mk .horizontal ij.1 ij.2)
  let S := keys.filter (fun k => Visible W tile ρ η k ∧ Isolated tile η k)
  have ok (k) (m : k ∈ S) := (Finset.mem_filter.mp m).2
  refine ⟨⟨S,fun k => k.midpoint tile,fun _ => 1 - ρ - 4 * η,fun k m => (ok k m).1.valid⟩,
    fun k m => (ok k m).2, fun k m => (ok k m).1.smooth,fun _ _ => le_rfl,?_⟩
  rintro ⟨d,i,j⟩ h clean
  refine Finset.mem_filter.mpr ⟨?_,h,clean⟩
  have ij : (i, j) ∈ A ×ˢ A := Finset.mem_product.mpr (near _ h)
  cases d
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ij)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ij)

theorem InsideLine.key (c : Covers t (rect L L)) (A : Accuracy τ ρ η κ)
    (N : InsideLine t L d p ρ η x)
    (S : Active W (complete t L) d p ρ η) (full : LongContacts W G ρ)
    (hi : meetLine t L d p x i) (hj : meetLine t L d p x j)
    (lt : level (complete t L) d i < level (complete t L) d j) :
    Contact.mk d i j ∈ G.keys := by
  let tile := complete t L
  have hx := N.side
  have pitch := N.pitch c hi hj lt
  have a := N.core i hi
  have b := N.core j hj
  have pr := A.split
  have near : |p.1 - transverse tile d 1 i| ≤ 1 :=
    abs_le.mpr (by unfold tile; constructor <;> linarith [abs_le.mp a,hx.1,hx.2])
  have yy := (N.ordered hi hj lt).2.1
  have short := S.extreme i j near yy (pitch.trans (by linarith [N.small]))
  have off := short.resolve_right (not_lt.mpr (abs_le.mpr (by
    constructor <;> linarith [abs_le.mp a, abs_le.mp b])))
  have face : (Contact.mk d i j).nearFace tile (d.physical p) := by
    simp only [Contact.nearFace, Contact.low, LinearIsometryEquiv.symm_apply_apply,
      transverse_center, level_center]
    exact ⟨near,yy⟩
  have valid : (Contact.mk d i j).Valid tile η ((Contact.mk d i j).midpoint tile)
      (1 - ρ - 4 * η) := by
    refine ⟨by change i ≠ j; rintro rfl; exact lt.ne rfl,
      by linarith [A.narrow,A.small,N.small], ?_⟩
    intro y hy
    simp only [band,mem_Icc,Contact.midpoint,Contact.low,Contact.high,transverse_center,tile] at hy
    refine ⟨N.pos,N.small.trans (by norm_num),(d.abs_sectionTile_angle _).trans_le
      (hi.tilt hx N.quiet),(d.abs_sectionTile_angle _).trans_le (hj.tilt hx N.quiet),?_,?_,?_⟩
    · simpa only [Contact.low,Contact.high,level_center] using pitch
    all_goals
      simp only [Contact.low,Contact.high,transverse_center,tile]
      apply abs_le.mpr
      constructor <;> linarith [hy.1,hy.2,abs_lt.mp off,N.pos]
  obtain ⟨z,u,v⟩ := S.site
  exact full.all _ ⟨⟨z,d.physical p,face,by simpa using u,by simpa using v⟩,valid⟩
    (Quiet.isolated N.hl N.quiet face valid)

end SquarePacking.SquareCovering.Sharp
