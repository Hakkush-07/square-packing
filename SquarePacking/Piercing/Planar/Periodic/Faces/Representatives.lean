module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Triangulation

/-! # One representative per face on the torus

Use the middle vertex in lexicographic order to distinguish one corner.
It has a unique translate in the half-open cell. In this way every face
is counted exactly once, including faces that cross a period boundary.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {x y z : Point 2}

def Middle (x y z : Point 2) : Prop :=
  (siteKey y < siteKey x ∧ siteKey x < siteKey z) ∨
    (siteKey z < siteKey x ∧ siteKey x < siteKey y)

theorem Middle.shift (h : Middle x y z) (u : Point 2) : Middle (x + u) (y + u) (z + u) := by
  simpa [Middle, siteKey, Prod.Lex.toLex_lt_toLex] using h

theorem Middle.not_cycle (h : Middle x y z) : ¬ Middle y z x := by
  rintro (⟨a,b⟩|⟨a,b⟩) <;> rcases h with ⟨c,d⟩ | ⟨c,d⟩ <;> order

theorem DTriangle.middle (t : DTriangle P x y z) :
    Middle x y z ∨ Middle y z x ∨ Middle z x y := by
  have a := siteKey_injective.ne t.ne
  have b := siteKey_injective.ne t.cycle.ne
  have c := siteKey_injective.ne t.cycle.cycle.ne
  unfold Middle
  rcases a.lt_or_gt with h | h <;> rcases b.lt_or_gt with g | g
  · exact Or.inr (Or.inl (Or.inr ⟨h,g⟩))
  · rcases c.lt_or_gt with f | f
    · exact Or.inl (Or.inr ⟨f,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨f,g⟩))
  · rcases c.lt_or_gt with f | f
    · exact Or.inr (Or.inr (Or.inr ⟨g,f⟩))
    · exact Or.inl (Or.inl ⟨h,f⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨g,h⟩))

theorem grid_rep_unique {r : ℝ} (hr : 0 < r) (hp : P.GridCell r)
    {a b : ↥P.marks} {u v : P.periods} (h : a.val + u.val = b.val + v.val) :
    a = b ∧ u = v := by
  obtain ⟨s, hs⟩ := (show u.val ∈ (gridPeriods 2 r).range by rw [← hp.1]; exact u.property)
  obtain ⟨t, ht⟩ := (show v.val ∈ (gridPeriods 2 r).range by rw [← hp.1]; exact v.property)
  have key (p : ↥P.marks) (i : Fin 2 → ℤ) :
      (fun j => ⌊(p.val + gridPeriods 2 r i) j / r⌋) = i := by
    rw [← cellBox_iff hr, add_sub_cancel_right, ← hp.2.1]
    exact hp.2.2 p p.property
  have st := key a s
  rw [hs, h, ← ht, key] at st
  subst s
  have uv : u = v := Subtype.ext (hs.symm.trans ht)
  subst u
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

/-- Ordered pairs completing a face at its middle vertex. -/
def middlePairs (P : PeriodicCover 2) (x : Point 2) :=
  {p : Point 2 × Point 2 | DTriangle P x p.1 p.2 ∧ Middle x p.1 p.2}

abbrev FaceIndex (P : PeriodicCover 2) := Fin (2 * P.marks.card)

/-- A table of positively oriented faces, with all the translates
and cyclic orders distinguished by their directed first edge. -/
structure PeriodFaces (P : PeriodicCover 2) where
  v : FaceIndex P → Fin 3 → Point 2
  face : ∀ i, DTriangle P (v i 0) (v i 1) (v i 2)
  complete : ∀ {x y z}, DTriangle P x y z →
    ∃ i j, ∃ u : P.periods, v i j + u.val = x ∧ v i (j + 1) + u.val = y
  unique : ∀ {i k j l} {u t : P.periods},
    v i j + u.val = v k l + t.val → v i (j + 1) + u.val = v k (l + 1) + t.val →
    i = k ∧ j = l ∧ u = t

namespace PeriodFaces

private theorem rotated {v : Fin 3 → Point 2} (h : DTriangle P (v 0) (v 1) (v 2)) (j : Fin 3) :
    DTriangle P (v j) (v (j+1)) (v (j+2)) := by
  fin_cases j
  · exact h
  · exact h.cycle
  · exact h.cycle.cycle

theorem atEdge (D : PeriodFaces P) (i : FaceIndex P) (j : Fin 3) :
    DTriangle P (D.v i j) (D.v i (j+1)) (D.v i (j+2)) := rotated (D.face i) j

private theorem recover {v : Fin 3 → Point 2} (h : Middle (v 0) (v 1) (v 2))
    (j : Fin 3) (t : Point 2) :
    Middle (v j + t) (v (j + 1) + t) (v (j + 2) + t) ↔ j = 0 := by
  have a := h.shift t
  fin_cases j
  · exact iff_of_true a rfl
  · exact iff_of_false a.not_cycle (by decide)
  · exact iff_of_false (fun b => Middle.not_cycle b a) (by decide)

private theorem middle_enumeration (count : ∀ x ∈ marked P, Nat.card (middlePairs P x) = 2) :
    Nonempty (FaceIndex P ≃ (Σ a : ↥P.marks, ↥(middlePairs P a.val))) := by
  have fiber (a : ↥P.marks) : Nat.card (middlePairs P a.val) = 2 :=
    count _ ⟨a, a.property, 0, by simp⟩
  have (a : ↥P.marks) : Finite (middlePairs P a.val) :=
    Nat.finite_of_card_ne_zero (by rw [fiber]; decide)
  exact ⟨finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin 2))
    P.marks.equivFin.symm).trans ((Equiv.prodComm _ _).trans
    ((Equiv.sigmaEquivProd _ _).symm.trans
      (Equiv.sigmaCongrRight fun a => (Finite.equivFinOfCardEq (fiber a)).symm))))⟩

theorem of_count
    (reps : ∀ {a b : ↥P.marks} {u v : P.periods}, a.val + u.val = b.val + v.val →
      a = b ∧ u = v)
    (count : ∀ x ∈ marked P, Nat.card (middlePairs P x) = 2) :
    Nonempty (PeriodFaces P) := by
  obtain ⟨e⟩ := middle_enumeration count
  let v (i : FaceIndex P) : Fin 3 → Point 2 := ![(e i).1.val, (e i).2.val.1, (e i).2.val.2]
  have tri (i) : DTriangle P (v i 0) (v i 1) (v i 2) := (e i).2.property.1
  have mid (i) : Middle (v i 0) (v i 1) (v i 2) := (e i).2.property.2
  have rep {x y z} (f : DTriangle P x y z) (m : Middle x y z) :
      ∃ i, ∃ u : P.periods, v i 0 + u.val = x ∧ v i 1 + u.val = y ∧ v i 2 + u.val = z := by
    obtain ⟨p, hp', u, rfl⟩ := f.vertex
    have t : DTriangle P p (y - u.val) (z - u.val) := by
      simpa [sub_eq_add_neg] using f.shift (-u)
    have b : Middle p (y - u.val) (z - u.val) := by
      simpa [sub_eq_add_neg] using m.shift (-u.val)
    let a : ↥P.marks := ⟨p, hp'⟩
    let w : ↥(middlePairs P a.val) := ⟨(y - u.val, z - u.val), t, b⟩
    refine ⟨e.symm ⟨a, w⟩, u, ?_⟩
    dsimp only [v]
    rw [e.apply_symm_apply]
    exact ⟨rfl, sub_add_cancel _ _, sub_add_cancel _ _⟩
  refine ⟨v, tri, ?_, ?_⟩
  · intro x y z h
    rcases h.middle with m | m | m
    · obtain ⟨i, u, a, b, _⟩ := rep h m
      exact ⟨i, 0, u, a, b⟩
    · obtain ⟨i, u, a, _, c⟩ := rep h.cycle m
      exact ⟨i, 2, u, c, a⟩
    · obtain ⟨i, u, _, b, c⟩ := rep h.cycle.cycle m
      exact ⟨i, 1, u, b, c⟩
  intro i k j l u t h₁ h₂
  have h₃ : v i (j+2) + u.val = v k (l+2) + t.val := by
    have f := (rotated (tri i) j).shift u
    rw [h₁, h₂] at f
    exact f.unique ((rotated (tri k) l).shift t)
  have shift (s : Fin 3) : v i (j+s) + u.val = v k (l+s) + t.val := by
    fin_cases s
    · simpa using h₁
    · exact h₂
    · exact h₃
  have middle : Middle (v k (l + -j) + t.val) (v k (l + -j + 1) + t.val)
      (v k (l + -j + 2) + t.val) := by
    rw [add_assoc l, add_assoc l, ← shift, ← shift, ← shift]
    simpa [← add_assoc] using (mid i).shift u.val
  have eq := (recover (mid k) _ t.val).mp middle
  have jl : j = l := (sub_eq_zero.mp (by rwa [sub_eq_add_neg] : l - j = 0)).symm
  subst l
  have all (a : Fin 3) : v i a + u.val = v k a + t.val := by
    simpa using shift (a - j)
  obtain ⟨ik, ut⟩ := reps (a := (e i).1) (b := (e k).1) (all 0)
  refine ⟨e.injective ?_, rfl, ut⟩
  subst t
  have yz : (e i).2.val = (e k).2.val :=
    Prod.ext (add_right_cancel (all 1)) (add_right_cancel (all 2))
  exact Sigma.ext ik (by
    generalize e i = a, e k = b at ik yz ⊢
    rcases a with ⟨a, y⟩
    rcases b with ⟨b, z⟩
    cases ik
    exact heq_of_eq (Subtype.ext yz))

end PeriodFaces
end SquarePacking.Piercing.Planar
