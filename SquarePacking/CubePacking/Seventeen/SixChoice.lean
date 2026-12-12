module

public import SquarePacking.CubePacking.Seventeen.Accounting

/-! # The six-tile case has room for at most one missing assignment

Each of the eleven edge tiles chooses a face centre, or an incident pair
consisting of a midpoint and a shifted vertex. In local coordinates there
are six face centres and three candidate arrows per available vertex.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open Finset Atom

def location (s : View) : Light → Point3
  | .inl f => facePoint (faceAt s f)
  | .inr (v, i) => shifted (cornerAt s v) (permute s i)

def midpoint (s : View) (e : Edge) := edgePoint (edgeAt s e)

def options (m : Fin 128) : Finset Light :=
  univ.filter (fun p => (match p with
    | .inl _ => true
    | .inr (v, _) => m.val.testBit v.val) = true)

theorem options_count : ∀ m ∈ shapes true,
    (options m).card = 12 + 3 * (needsCenter true m).toNat := by decide +kernel

variable {P : Room}

/-- A representative for a tile active at the edge midpoints. -/
def represents (q : UnitCube) (s : View) (p : Light) : Prop :=
  location s p ∈ q.closedTile ∧ match p with
  | .inl _ => True
  | .inr (v, i) => midpoint s (edge v i) ∈ q.closedTile ∧ (∀ f, ¬onFace q f) ∧
      ∀ j : Direction, j ≠ i →
        |q.center (permute s i) - 3 / 2| ≤
          sign (cornerAt s v) (permute s j) * (q.center (permute s j) - 3 / 2)

/-- With at most two light marks and no face centre, a shifted mark comes
with the midpoint of its own edge, in every signed view. -/
theorem natural_pair (q : UnitCube) (s : View)
    (hq : q.closedTile ⊆ container 3) (hc : (light q).card ≤ 2) : ∃ p, represents q s p := by
  by_cases h : ∃ f, onFace q f
  · obtain ⟨f, hf⟩ := h
    obtain ⟨g, rfl⟩ := Finite.surjective_of_injective (face_injective s) f
    exact ⟨.inl g, hf, trivial⟩
  push Not at h
  obtain ⟨C⟩ := Chart.exists_chart q
  have ho := C.ordered hq
  obtain ⟨v, hw, hm, hd⟩ := C.pair ho ho.light_hit h hc
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective (corner_injective s) v
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective (permute_injective s) (C.p 2)
  refine ⟨.inr (u, i), ?_, ?_, h, ?_⟩
  · simpa only [location, hu, hi] using hw
  · simpa only [midpoint, edgeAt_eq, hu, hi] using hm
  · intro j hj
    rw [hu, hi]
    exact hd _ (hi ▸ (permute_injective s).ne hj)

structure Choice (D : Diagram P true) where
  pick : ↥P.active → Light
  rep : ∀ t : ↥P.active, represents (P.tile t) D.view (pick t)

namespace Choice

variable {D : Diagram P true} (C : Choice D)

theorem exists_choice (D : Diagram P true) :
    Nonempty (Choice D) := by
  have hc : P.off.card = 6 := D.size
  have use (t : ↥P.active) : ∃ p, represents (P.tile t) D.view p := by
    have hs := (single_le_sum (f := P.excess) (fun _ _ => Nat.zero_le _)
      (mem_univ t.val)).trans (P.six_extra hc)
    rw [P.excess_active t.property] at hs
    exact natural_pair _ _ (P.inside t) (by omega)
  choose pick rep using use
  exact ⟨⟨pick, rep⟩⟩

def chosen := univ.image C.pick

theorem inj : Function.Injective C.pick := by
  intro i j he
  have hi := (C.rep i).1
  rw [he] at hi
  exact Subtype.ext (P.same hi (C.rep j).1)

theorem card : C.chosen.card = 11 := by
  rw [chosen, card_image_of_injective _ C.inj, card_univ, Fintype.card_coe]
  have h₁ := P.accounts.2.2
  have h₂ : P.off.card = 6 := D.size
  omega

theorem member {p : Light} (hp : p ∈ C.chosen) :
    ∃ t : ↥P.active, C.pick t = p ∧ represents (P.tile t) D.view p := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hp
  exact ⟨t, rfl, C.rep t⟩

theorem free {v i} (hv : Sum.inr (v, i) ∈ C.chosen) : D.free v := by
  obtain ⟨t, _, ht⟩ := C.member hv
  exact D.toSlots.free_of_shift t.property ht.1

theorem subset : C.chosen ⊆ options D.mask := by
  intro p hp
  rw [options, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases p with f | ⟨v, i⟩
  · rfl
  · exact (D.shape.2.2 _).trans (C.free hp)

private theorem reserve :
    ∃ R : Finset Light, R.card = 3 * D.center.toNat ∧ Disjoint R C.chosen ∧
      ∀ p ∈ R, ∃ f, p = Sum.inl f := by
  by_cases hc : D.center
  · obtain ⟨t, ht, _, hh⟩ := D.toSlots.central_tile hc
    have he (i : Direction) :
        ∃ f : Face, (faceAt D.view f).val / 2 = i.val ∧ onFace (P.tile t) (faceAt D.view f) := by
      have sur := Finite.surjective_of_injective (face_injective D.view)
      rcases hh i with h | h
      · obtain ⟨f, hf⟩ := sur (side 0 i)
        exact ⟨f, by rw [hf]; fin_cases i <;> decide, hf.symm ▸ h⟩
      · obtain ⟨f, hf⟩ := sur (side 7 i)
        exact ⟨f, by rw [hf]; fin_cases i <;> decide, hf.symm ▸ h⟩
    choose f hf hit using he
    let g : Direction → Light := fun i => .inl (f i)
    have injg : Function.Injective g := by
      intro i j e
      have h : f i = f j := Sum.inl.inj e
      exact Fin.ext (by rw [← hf, h, hf])
    refine ⟨univ.image g, by rw [card_image_of_injective _ injg, hc]; simp [Direction], ?_, ?_⟩
    · apply disjoint_left.mpr
      intro p hp hp'
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      obtain ⟨u, _, hu⟩ := C.member hp'
      have eq := P.same (hit i) hu.1
      exact mem_compl.mp u.property (eq ▸ ht)
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact ⟨f i, rfl⟩
  · exact ⟨∅, by simp [Bool.eq_false_iff.mpr hc], by simp, by simp⟩

/-- Two omitted arrows, or an omitted arrow and face in the noncentral case,
would exceed the total capacity of the available corners and faces. -/
theorem almost_all :
    ∃ U : Finset Light, U ⊆ options D.mask ∧ #(options D.mask \ U) ≤ 1 ∧
      (∀ v i, Sum.inr (v, i) ∈ U → Sum.inr (v, i) ∈ C.chosen) ∧
      (D.center = false → U = C.chosen) := by
  obtain ⟨R, hr, hd, hm⟩ := C.reserve
  have hs : R ⊆ options D.mask := by
    intro p hp
    obtain ⟨f, rfl⟩ := hm p hp
    simp [options]
  refine ⟨R ∪ C.chosen, union_subset hs C.subset, ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset (union_subset hs C.subset), card_union_of_disjoint hd, hr,
      options_count _ D.shape.1, D.shape.2.1, C.card]
    omega
  · intro v i hi
    rcases mem_union.mp hi with hx | hx
    · obtain ⟨f, he⟩ := hm _ hx
      cases he
    · exact hx
  · intro hc
    rw [hc] at hr
    simp at hr
    simp [hr]

end Choice

end SquarePacking.CubePacking.Seventeen
