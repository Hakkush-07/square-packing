module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Layout
public import SquarePacking.CubePacking.Seventeen.FaceTest.Normal

/-! # From the chord alternatives back to physical segments -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable {q : UnitCube} {v : Vertex} {k i j : Direction} {s : View} {f : Face}

private theorem reflect (v : Vertex) (j l : Direction) (a : Point3) :
    radial v a l = if l = j then -radial (other v j) a l else radial (other v j) a l := by
  have h : ∀ v j l, (other v j).val.testBit l.val =
      if l = j then !(v.val.testBit l.val) else v.val.testBit l.val := by decide +kernel
  by_cases e : l = j
  · subst l
    cases b : v.val.testBit j.val <;> simp [radial,sign,h,b]
  · simp [e,radial,sign,h]

private theorem physical (L : Layout q v k i j) (hf : faceAt s f = side v k)
    (hki : k ≠ i) (hij : i ≠ j) (hjk : j ≠ k) {e g : Edge}
    (he : edgeAt s e = edge v i) (hg : edgeAt s g = edge (other v j) i) (p r : ℝ) :
    (Inside L.matrix (L.x - 1 / 2 - r) (L.y - p) (L.z - 1 / 2) →
      edgeOffset s e f (sign v i * p) r ∈ q.closedTile) ∧
    (Inside L.matrix (L.x - 1 / 2 - r) (L.y - p) (L.z + 1 / 2) →
      edgeOffset s g f (sign v i * p) r ∈ q.closedTile) := by
  have twice : sign v i * (sign v i * p) = p := by unfold sign; split <;> ring
  have eq : sign (other v j) i = sign v i := by
    have aux : ∀ v j i, i ≠ j → (other v j).val.testBit i.val = v.val.testBit i.val :=
      by decide +kernel
    simp only [sign,aux v j i hij]
  have sideEq : ∀ v j k, j ≠ k → side v k = side (other v j) k := by decide +kernel
  have hf' := hf.trans (sideEq v j k hjk)
  constructor
  · intro h
    apply L.mem
    simpa only [EdgeSegments.radial_offset he hf hki.symm,hki,hij.symm,hjk,↓reduceIte,
      twice,add_zero,sub_add_eq_sub_sub] using h
  · intro h
    apply L.mem
    rw [reflect v j k,reflect v j i,reflect v j j]
    simpa only [EdgeSegments.radial_offset hg hf' hki.symm,hki,hij,hij.symm,hjk,hjk.symm,
      ↓reduceIte,eq,twice,add_zero,sub_neg_eq_add,sub_add_eq_sub_sub] using h

theorem opposite [FaceTest.Cover] (L : Layout q v k i j) (hl : (light q).card = 1)
    (hf : faceAt s f = side v k) (ha : onFace q (faceAt s f))
    (hki : k ≠ i) (hij : i ≠ j) (hjk : j ≠ k) {e g : Edge}
    (he : edgeAt s e = edge v i) (hg : edgeAt s g = edge (other v j) i)
    (h₁ : midpoint s e ∉ q.closedTile) (h₂ : midpoint s g ∉ q.closedTile) :
    ∃ p ∈ q.closedTile, p ∈ segments s e f ∨ p ∈ segments s g f := by
  have h := L.data hl (hf ▸ ha) hki hij hjk
  have result := physical L hf hki hij hjk he hg
  have hit : Hit L.matrix L.x L.y L.z := by
    rcases le_total (2 / 5) L.x with hx | hx
    · exact paired (good L.frame) h hx L.h₁
    have mid (a : Edge) : edgeOffset s a f 0 0 = midpoint s a := by
      funext l
      simp [edgeOffset]
    apply centre h hx
    · intro a
      exact h₁ (by simpa [mid] using (result 0 0).1 (by simpa using a))
    · intro a
      exact h₂ (by simpa [mid] using (result 0 0).2 (by simpa using a))
  obtain ⟨p,r,hp,hh⟩ := hit
  have seg (a : Edge) : edgeOffset s a f (sign v i * p) r ∈ segments s a f := by
    have hab : |sign v i * p| = |p| := by unfold sign; split <;> simp
    refine ⟨sign v i * p, ?_⟩
    rcases hp with ⟨ht,rfl⟩ | ⟨ht,rfl⟩
    · exact .inl ⟨hab.trans_le ht,rfl⟩
    · exact .inr ⟨hab.trans_le ht,rfl⟩
  rcases hh with hh | hh
  · exact ⟨_,(result p r).2 hh,.inr (seg g)⟩
  · exact ⟨_,(result p r).1 hh,.inl (seg e)⟩

end

end SquarePacking.CubePacking.Seventeen.FaceTest
