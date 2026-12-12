module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Lines

/-! # Short segments covered by an edge tile with one light mark -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

/-- Move along the edge by t and outwards on face f by r. -/
def edgeOffset (s : View) (e : Edge) (f : Face) (t r : ℝ) : Point3 := fun j =>
  midpoint s e j + (if j = along (edgeAt s e) then t else 0) +
    (if j.val = (faceAt s f).val / 2 then
      (if (faceAt s f).val % 2 = 1 then r else -r) else 0)

/-- The two short test segments in the edge and face arguments. -/
def segments (s : View) (e : Edge) (f : Face) : Set Point3 :=
  {p | ∃ t : ℝ, (|t| ≤ 7 / 40 ∧ p = edgeOffset s e f t 0) ∨
    (|t| ≤ 93 / 500 ∧ p = edgeOffset s e f t (1 / 10))}

def incident (e : Edge) (f : Face) : Prop := ∃ v i k, e = edge v i ∧ i ≠ k ∧ f = side v k

namespace EdgeSegments

private theorem physical {s : View} {e : Edge} {f : Face} {v : Vertex} {i : Direction}
    (he : edgeAt s e = edge v i) (hi : incident e f) :
    ∃ j, i ≠ j ∧ faceAt s f = side v j := by
  obtain ⟨w, a, b, rfl, ne, rfl⟩ := hi
  rw [edgeAt_eq, eq_comm, edges_distinct] at he
  refine ⟨permute s b, he.1 ▸ (permute_injective s).ne ne, ?_⟩
  rw [faceAt_eq]
  have h : ∀ u k l, k ≠ l → side (other u k) l = side u l := by decide +kernel
  rcases he.2 with hn | hn
  · rw [hn]
  · rw [← hn, h v i _ (he.1 ▸ (permute_injective s).ne ne)]

theorem radial_offset {s : View} {e : Edge} {f : Face} {v : Vertex} {i j : Direction}
    (he : edgeAt s e = edge v i) (hf : faceAt s f = side v j) (hij : i ≠ j)
    (k : Direction) (t r : ℝ) :
    radial v (edgeOffset s e f t r) k =
      if k = i then sign v k * t else 1 / 2 + (if k = j then r else 0) := by
  have a : ∀ v i, along (edge v i) = i := by decide +kernel
  have b : ∀ v i, (side v i).val / 2 = i.val ∧
    ((side v i).val % 2 = 1 ↔ v.val.testBit i.val = true) := by decide +kernel
  have h := radial_edge v i k
  unfold radial at h ⊢
  simp only [edgeOffset, midpoint, he, hf, a, (b v j).1, (b v j).2, Fin.val_inj]
  by_cases hki : k = i
  · subst k
    simp only [hij, ↓reduceIte] at h ⊢
    linarith
  by_cases hkj : k = j
  · subst k
    simp only [hki, sign, ↓reduceIte] at h ⊢
    cases hb : v.val.testBit j.val <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith
  simp only [hki, hkj, ↓reduceIte, add_zero] at h ⊢
  exact h

end EdgeSegments

/-- With just one light mark, an edge tile covers the central segment of length
7/20 and the parallel segment of length 93/250 on each incident face. -/
theorem edgeSegments [EdgeSegments.Cover] [Patch.Oblique.Certificate]
    (q : UnitCube) (s : View) (v : Vertex) (i : Direction) (f : Face)
    (hq : q.closedTile ⊆ container 3) (hl : (light q).card = 1)
    (rep : represents q s (.inr (v, i))) (hi : incident (edge v i) f) :
    segments s (edge v i) f ⊆ q.closedTile := by
  obtain ⟨C⟩ := Chart.exists_chart q
  obtain ⟨hp, hv, h⟩ := EdgeSegments.lines C hq hl rep
  have he : edgeAt s (edge v i) = edge C.v (C.p 2) := by
    rw [edgeAt_eq, hp]
    rcases hv with hv | hv
    · rw [hv]
    · rw [hv, view_other, edge_other]
  obtain ⟨j, hj, hf⟩ := EdgeSegments.physical he hi
  obtain ⟨k,rfl⟩ := C.p.surjective j
  have eq := EdgeSegments.radial_offset he hf hj
  have hs (t : ℝ) : |sign C.v (C.p 2) * t| = |t| := by
    unfold sign
    split <;> simp
  rintro p ⟨t, ⟨ht,rfl⟩ | ⟨ht,rfl⟩⟩
  · apply C.mem
    simpa [eq] using h.edge (sign C.v (C.p 2) * t) (by rwa [hs])
  · apply C.mem
    fin_cases k
    · simpa [eq, show (2 : ℝ)⁻¹ + 10⁻¹ = 3 / 5 by norm_num] using
        h.first (sign C.v (C.p 2) * t) (by rwa [hs])
    · simpa [eq, show (2 : ℝ)⁻¹ + 10⁻¹ = 3 / 5 by norm_num] using
        h.second (sign C.v (C.p 2) * t) (by rwa [hs])
    · exact (hj rfl).elim

end SquarePacking.CubePacking.Seventeen
