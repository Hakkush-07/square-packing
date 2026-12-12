module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Paired
public import SquarePacking.CubePacking.Seventeen.EdgeSegments

/-! # Locating the unique light mark and choosing axes in its face -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

/-- The last two axes need not be in sorted order. The second is parallel
to the tested segments. -/
structure Layout (q : UnitCube) (v : Vertex) (k i j : Direction) where
  matrix : Mat
  x : ℝ
  y : ℝ
  z : ℝ
  frame : IsFrame matrix
  hy : 0 ≤ y
  hz : 0 ≤ z
  yx : y ≤ x
  zx : z ≤ x
  wall : x ≤ 1 / 2 + margin matrix 0
  h₁ : y ≤ 1 / 2
  h₂ : z ≤ 1 / 2
  face : Inside matrix (x - 1 / 2) y z
  mem : ∀ a, Inside matrix (x - radial v a k) (y - radial v a i) (z - radial v a j) →
    a ∈ q.closedTile

variable {q : UnitCube} {v : Vertex} {k i j : Direction}

theorem single (hl : (light q).card = 1) (hf : onFace q (side v k))
    {w : Vertex} {l : Direction} (h : onFace q (side w l)) : side w l = side v k :=
  Sum.inl.inj (Finset.card_le_one.mp hl.le (.inl _) (mem_light.mpr h) (.inl _) (mem_light.mpr hf))

theorem no_shift (hl : (light q).card = 1) {f : Face} (hf : onFace q f)
    (v : Vertex) (k : Direction) : shifted v k ∉ q.closedTile := by
  intro h
  have he := Finset.card_le_one.mp hl.le (.inr (v,k)) (mem_light.mpr h)
    (.inl f) (mem_light.mpr hf)
  cases he

theorem layout [Orientation.Cover] (go : ∀ {R : Mat}, IsFrame R → ∀ l, Good R l)
    (hq : q.closedTile ⊆ container 3) (hl : (light q).card = 1)
    {f : Face} (hf : onFace q f) (ma : ∀ u a, f = side u a → a = k)
    (hki : k ≠ i) (hij : i ≠ j) (hjk : j ≠ k) :
    ∃ v, f = side v k ∧ Nonempty (Layout q v k i j) := by
  obtain ⟨C⟩ := Chart.exists_chart q
  have o := C.ordered hq
  have hs : ¬ShiftHit C.matrix C.x C.y C.z := by
    intro h
    obtain ⟨u, _, hu⟩ := C.on_shift h
    exact no_shift hl hf _ _ hu
  have he := o.light_hit.resolve_right hs
  have sideEq : f = side C.v (C.p 0) := Sum.inl.inj (Finset.card_le_one.mp hl.le
    (.inl f) (mem_light.mpr hf) (.inl _) (mem_light.mpr (C.on_face he)))
  have hk := ma _ _ sideEq
  refine ⟨C.v, by rwa [← hk], ?_⟩
  have hy := (middle (go o.frame) o hs).le
  have hz := o.zy.trans hy
  have hm : (C.p 1 = i ∧ C.p 2 = j) ∨ (C.p 1 = j ∧ C.p 2 = i) := by
    have a := C.p.injective.ne (by decide : (0 : Direction) ≠ 1)
    have b := C.p.injective.ne (by decide : (2 : Direction) ≠ 0)
    have c := C.p.injective.ne (by decide : (1 : Direction) ≠ 2)
    rw [hk] at a b
    have cases3 : ∀ k i j u w : Direction, k ≠ i → i ≠ j → j ≠ k → k ≠ u → w ≠ k → u ≠ w →
        (u = i ∧ w = j) ∨ (u = j ∧ w = i) := by decide +kernel
    exact cases3 k i j _ _ hki hij hjk a b c
  rcases hm with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨⟨_,_,_,_,o.frame,o.pos.trans o.zy,o.pos,o.yx,o.zy.trans o.yx,
      o.wallX,hy,hz,he,?_⟩⟩
    intro p h
    exact C.mem _ (by rwa [hk,a,b])
  · refine ⟨⟨yz C.matrix,_,_,_,o.frame.reindex _ _,o.pos,o.pos.trans o.zy,
      o.zy.trans o.yx,o.yx,?_,hz,hy,inside_yz.mpr he,?_⟩⟩
    · rw [yz,margin_perm]
      exact o.wallX
    · intro p h
      exact C.mem _ (by rw [hk,a,b]; exact inside_yz.mp h)

private theorem reverse (v : Vertex) (i j : Direction) :
    radial v (facePoint (side (other v i) i)) j = if j = i then -(1 / 2) else 0 := by
  have h : ∀ v i, (side (other v i) i).val / 2 = i.val ∧
    ((side (other v i) i).val % 2 = 1 ↔ v.val.testBit i.val = false) := by decide +kernel
  simp only [radial,facePoint,(h v i).1,(h v i).2,Fin.val_inj]
  by_cases he : j = i
  · subst j
    cases hi : v.val.testBit i.val <;> simp [sign,hi]
  · simp [he]

theorem Layout.data (L : Layout q v k i j) (hl : (light q).card = 1)
    (hf : onFace q (side v k)) (hki : k ≠ i) (hij : i ≠ j) (hjk : j ≠ k) :
    Data L.matrix L.x L.y L.z := by
  have axis : ∀ u a v b, side u a = side v b → a = b := by decide +kernel
  have miss {l : Direction} (hne : l ≠ k) (w : Vertex) : ¬ onFace q (side w l) :=
    fun h => hne (axis _ _ _ _ (single hl hf h))
  refine ⟨L.frame,L.hy,L.hz,L.yx,L.zx,L.wall,L.h₂,L.face,?_,?_,?_,?_⟩
  · intro h
    exact miss hki.symm v (L.mem _ (by simpa [hki,hij.symm] using h))
  · intro h
    exact miss hki.symm (other v i) (L.mem _
      (by simpa only [reverse,hki,hij.symm,↓reduceIte,sub_zero,sub_neg_eq_add] using h))
  · intro h
    exact miss hjk v (L.mem _ (by simpa [hjk.symm,hij] using h))
  · rintro (h|h)
    · exact no_shift hl hf v j (L.mem _ (by simpa [hjk.symm,hij] using h))
    · exact no_shift hl hf (other v j) j
        (L.mem _ (by simpa [hjk.symm,hij,sub_neg_eq_add] using h))

end

end SquarePacking.CubePacking.Seventeen.FaceTest
