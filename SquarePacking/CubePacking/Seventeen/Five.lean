module

public import SquarePacking.CubePacking.Seventeen.Bridge

/-! # From the local tests to the final assignment obstruction -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Owners

open Atom

variable {P : Room} {D : Diagram P false} (O : Owners D)

theorem valid_square [Orientation.Cover] [Patch.Oblique.Certificate]
    (h : CornerPatch) (G : FiveGeometry) (v : Vertex) (i j : Direction)
    (hij : i ≠ j) : Valid O.truth (square v i j) := by
  have hk : ∀ i j, i ≠ j → third i j ≠ i := by decide +kernel
  have step (a : Atom) (l : List Atom) : (∃ b ∈ a :: l, O.truth b) ↔
      O.truth a ∨ ∃ b ∈ l, O.truth b := by simp
  have stop : (∃ a ∈ ([] : List Atom), O.truth a) ↔ False := by simp
  have done {α : Type} (f : α → Prop) : (∀ a ∈ ([] : List α), f a) ↔ True := by simp
  simp only [square, Valid, Rule.Valid, List.forall_mem_cons, done,
    step, stop, and_true, or_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, n, f⟩
    exact O.perpendicular hij b n f
  · rintro ⟨a, b, p, q⟩
    by_contra! he
    exact O.cross_pair h G v i j hij a b he.1 he.2 p q
  · rintro ⟨b, d, n⟩
    refine or_iff_not_imp_left.mpr fun hv => or_iff_not_imp_left.mpr fun hu => ?_
    exact O.near_relay h G v i j hij b hv hu (O.directed_wings d) (O.directed_wings n)
  · rintro ⟨b, d, f⟩
    refine or_iff_not_imp_left.mpr fun hv => or_iff_not_imp_left.mpr fun hu => ?_
    exact O.far_relay h G v i j hij b hv hu (O.directed_wings d) f
  · rintro ⟨b, o, f, r⟩
    refine or_iff_not_imp_left.mpr fun hv => or_iff_not_imp_left.mpr fun hu => ?_
    exact O.relay G.four hij b hv (.inl hu) o f r
  · rintro ⟨a, b, o, f, r⟩
    exact or_iff_not_imp_left.mpr fun hv => O.relay G.four hij b hv
      (.inr ⟨j, hij.symm, a⟩) o f r
  · rintro ⟨a, b, o, f, r⟩
    exact or_iff_not_imp_left.mpr fun hv => O.relay G.four hij b hv
      (.inr ⟨_, hk i j hij, a⟩) o f r
  · rintro ⟨f, t, m, x, n⟩
    exact (O.two_face G v i j hij (O.two_exact t m) x (O.directed_wings n)).1 f
  · rintro ⟨f, b, t, m, x, n⟩
    exact (O.two_face G v i j hij (O.two_exact t m) x (O.directed_wings n)).2 b f

theorem reject [FaceTest.Cover] [Orientation.Cover] [Patch.Oblique.Certificate]
    (O : Owners D) (h : CornerPatch) (motion : MotionTest)
    (G : FiveGeometry) : False := by
  apply no_assignment false O.truth
  refine valid_append (D.valid_initial (fun _ => Iff.rfl) Iff.rfl (fun _ => Iff.rfl)) ?_
  have cornersOk : Valid O.truth corners := by
    apply valid_corners
    · exact fun v => O.split_corner h motion v
    · intro v i ha
      have ha' : O.aims v i := ha
      exact D.toSlots.free_of_shift (O.active _) (i := permute D.view i) ha'.1.1
    · exact fun v i ha => ⟨v, i, ha, rfl⟩
  have sq : Valid O.truth squares := by
    apply valid_flat
    rintro ⟨v, i⟩ _
    apply valid_flat
    intro j hj
    exact O.valid_square h G v i j (Ne.symm (bne_iff_ne.mp (List.mem_filter.mp hj).2))
  exact valid_append (valid_append (valid_append (valid_append
    (valid_append O.valid_faces cornersOk) (O.valid_roles G.toRoleGeometry))
      O.valid_exceptional) O.valid_protection) sq

end SquarePacking.CubePacking.Seventeen.Owners
