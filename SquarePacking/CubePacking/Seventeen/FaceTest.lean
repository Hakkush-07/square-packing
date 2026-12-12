module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Physical

/-! # A face tile must meet one of two opposite edge tiles

For an arbitrary orientation of the tile, the two candidate vertical chords
have transverse coordinates differing by at most 207/500. The farther line
misses both shifts. The nearer line must meet one of the short segments.
The small-centre case instead uses a four-point argument or a single chord.
-/

public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

variable [FaceTest.Cover] [Orientation.Cover]

/-- The face tile may contain an additional midpoint. -/
theorem faceTest (q : UnitCube) (s : View) (v : Vertex) (i j : Direction) (hij : i ≠ j) :
    let f := side v (third i j)
    let e := edge v i
    let g := edge (other v j) i
    q.closedTile ⊆ container 3 → (light q).card = 1 → onFace q (faceAt s f) →
    midpoint s e ∉ q.closedTile → midpoint s g ∉ q.closedTile →
    ∃ p ∈ q.closedTile, p ∈ segments s e f ∨ p ∈ segments s g f := by
  intro f e g hq hl hf he hg
  have dirs : ∀ i j, i ≠ j → third i j ≠ i ∧ j ≠ third i j := by decide +kernel
  have a := (permute_injective s).ne (dirs i j hij).1
  have b := (permute_injective s).ne hij
  have c := (permute_injective s).ne (dirs i j hij).2
  have axis : ∀ u a v b, side u a = side v b → b = a := by decide +kernel
  have hside : faceAt s f = side (cornerAt s v) (permute s (third i j)) := faceAt_eq s v _
  obtain ⟨w, hw, ⟨L⟩⟩ := FaceTest.layout FaceTest.good hq hl hf
    (fun _ _ ht => axis _ _ _ _ (hside.symm.trans ht)) a b c
  have edges : ∀ u w k i j, k ≠ i → i ≠ j → j ≠ k → side u k = side w k →
      (edge u i = edge w i ∧ edge (other u j) i = edge (other w j) i) ∨
      (edge u i = edge (other w j) i ∧ edge (other u j) i = edge w i) := by decide +kernel
  have left : edgeAt s e = edge (cornerAt s v) (permute s i) := edgeAt_eq s v _
  have right : edgeAt s g = edge (other (cornerAt s v) (permute s j)) (permute s i) := by
    rw [← view_other]
    exact edgeAt_eq s _ _
  rcases edges _ _ _ _ _ a b c (hside.symm.trans hw) with h | h
  · exact FaceTest.opposite L hl hw hf a b c (left.trans h.1) (right.trans h.2) he hg
  · obtain ⟨p,hp,ht⟩ := FaceTest.opposite L hl hw hf a b c (right.trans h.2) (left.trans h.1) hg he
    exact ⟨p,hp,ht.symm⟩

end SquarePacking.CubePacking.Seventeen
