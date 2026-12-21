module

public import SquarePacking.CubePacking.Seventeen.Bridge

/-! # From the six vertices tested in an assignment to both full rectangles -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

def WingVertices (s : View) (e : Edge) (q : UnitCube) : Prop :=
  ∀ f, incident e f → ∀ t r : ℝ, |t| = 1 / 5 → (r = 0 ∨ r = 1 / 10) →
    edgeOffset s e f t r ∈ q.closedTile

variable {s : View} {e : Edge} {q : UnitCube} {v : Vertex} {i : Direction}

private theorem mix (f : Face) {t r t' r' a : ℝ}
    (h : edgeOffset s e f t r ∈ q.closedTile)
    (h' : edgeOffset s e f t' r' ∈ q.closedTile) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    edgeOffset s e f (a * t + (1-a) * t') (a * r + (1-a) * r') ∈ q.closedTile := by
  convert (convex_tile q) h h' ha.1 (sub_nonneg.mpr ha.2) (by ring) using 1
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeOffset]
  split_ifs <;> ring

theorem WingVertices.wings (h : WingVertices s e q) : wings s e q := by
  intro f hf t r ht hr
  have edgeLine (x : ℝ) (hx : x = 0 ∨ x = 1 / 10) :
      edgeOffset s e f t x ∈ q.closedTile := by
    have a := h f hf (1 / 5) x (by norm_num) hx
    have b := h f hf (-(1 / 5)) x (by norm_num) hx
    have ht' := abs_le.mp ht
    convert mix f a b (show (5*t+1)/2 ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩) using 2 <;> ring
  convert mix f (edgeLine _ (.inr rfl)) (edgeLine _ (.inl rfl))
    (show 10*r ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    using 2 <;> ring

theorem wings.fifth_mem (h : wings s (edge v i) q) : fifth s v i ∈ q.closedTile := by
  obtain ⟨j, hj⟩ : ∃ j : Direction, i ≠ j := by fin_cases i <;> decide
  let f := side v j
  let a := permute s i
  let u := cornerAt s v
  have bound : |sign u a / 5| ≤ 1 / 5 := by unfold sign; split <;> norm_num
  have eq : fifth s v i = edgeOffset s (edge v i) f (sign u a / 5) 0 := by
    have along_i : along (edgeAt s (edge v i)) = a := by
      rw [edgeAt_eq]
      exact (show ∀ v i, along (edge v i) = i by decide +kernel) _ _
    have mid : midpoint s (edge v i) a = 3 / 2 := by
      simp [midpoint, edgePoint, along_i]
    ext k
    by_cases hk : k = a
    · subst k
      simp only [fifth, edgeOffset, along_i, mid, show permute s i = a from rfl,
        u, ↓reduceIte, neg_zero, ite_self, add_zero]
    · simp only [fifth, edgeOffset, along_i, show permute s i = a from rfl,
        hk, ↓reduceIte, neg_zero, ite_self, add_zero]
  rw [eq]
  exact h f ⟨v, i, j, rfl, hj, rfl⟩ _ _ bound (.intro le_rfl (by norm_num))

structure CornerVertices (s : View) (v : Vertex) (i : Direction) (q : UnitCube) : Prop where
  mark : location s (.inr (v,i)) ∈ q.closedTile
  vertices : WingVertices s (edge v i) q
  probes : cornerTest s v i q

theorem CornerVertices.pointsTo (h : CornerVertices s v i q) : pointsTo s v i q := by
  have w := h.vertices.wings
  exact ⟨h.mark, w, h.probes, w.fifth_mem,
    wings.fifth_mem (v := other v i) (by rwa [edge_other])⟩

/-- The single-midpoint checks only test rectangle vertices and probes. -/
def AssignmentChecks : Prop := ∀ q s v i, q.closedTile ⊆ container 3 →
  mids q = {edgeAt s (edge v i)} → ¬fullEnd s (edge v i) q → ¬several s q →
  (∃ w j, shifted w j ∈ q.closedTile) →
  CornerVertices s v i q ∨ CornerVertices s (other v i) i q ∨
    ∃ j, j ≠ i ∧ takesFace s (edge v i) (side v j) q

theorem AssignmentChecks.roles (h : AssignmentChecks) : RoleGeometry := by
  constructor
  intro q s v i inside mid full few hit
  exact (h q s v i inside mid full few hit).imp CornerVertices.pointsTo
    (fun rest => rest.imp_left CornerVertices.pointsTo)

end SquarePacking.CubePacking.Seventeen
