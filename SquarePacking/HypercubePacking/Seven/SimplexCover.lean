module

public import SquarePacking.HypercubePacking.Seven.Simplex.Domain
public import SquarePacking.HypercubePacking.Seven.Simplex.Interpolation
public import SquarePacking.HypercubePacking.Seven.Simplex.Products
import Mathlib.Tactic.Linarith

/-! # The finite simplex check in dimension seven

A leaf uses a single test for all seven vertices. The marked pairs in the
spectral inequality are arbitrary. The verifier can sort rounded lower bounds
for the products independently at each vertex.
-/

@[expose] public section
noncomputable section
open Finset
namespace SquarePacking.HypercubePacking.Seven

/-- A lower bound using the fifteen smallest rounded products works for every marking. -/
theorem spectral_vertex_of_products {p : Vec} {L : Axis × Axis → ℝ} {T : Finset (Axis × Axis)}
    {E : ℝ} (hn : ∀ a ∈ pairs, 0 ≤ L a) (hl : ∀ a ∈ pairs, L a ≤ p a.1 * p a.2)
    (ht : T ⊆ pairs) (hc : T.card = 15) (hs : ∀ a ∈ T, ∀ b ∈ pairs \ T, L a ≤ L b)
    (he : E ≤ Q ∅ p - remainder ∅ p + ∑ a ∈ T, L a)
    (M : Finset (Axis × Axis)) (hm : M.card ≤ 6) : E ≤ Q M p := by
  unfold Q at he ⊢
  linarith only [he, fifteen_le_remainder hn hl ht hc hs hm]

def simplexLeaf (v : Vertices) : Prop :=
  Valid v ∧ ((∀ M : Finset (Axis × Axis), M.card ≤ 6 → ∀ j, spectralError v ≤ Q M (v j)) ∨
    (∀ j, quadraticError v ≤ G (v j)))

/-- The same edge must be used in both children. The traversal order is irrelevant. -/
inductive SimplexTree : ℕ → Vertices → Prop where
  | leaf {n v} (test : simplexLeaf v) : SimplexTree n v
  | split {n v} {i j : Axis} (ne : i ≠ j)
      (left : SimplexTree n (bisect v i j)) (right : SimplexTree n (bisect v j i)) :
      SimplexTree (n + 1) v

/-- External input from seven.cpp. The initial vertices and depth budget are fixed. -/
def SimplexCover : Prop := ∀ k : Fin 6, SimplexTree 44 (roots k)

theorem SimplexTree.sound {n : ℕ} {v : Vertices} (tree : SimplexTree n v)
    {p : Vec} (hp : p ∈ convexHull ℝ (Set.range v))
    (M : Finset (Axis × Axis)) (hm : M.card ≤ 6) : 0 ≤ Q M p ∨ 0 ≤ G p := by
  induction tree with
  | leaf test =>
    obtain ⟨W, rfl⟩ := Weights.of_mem hp
    rcases test with ⟨hv, h | h⟩
    · exact .inl ((sub_nonneg.mpr (W.lower (h M hm))).trans (W.spectral_interpolation hv M))
    · exact .inr ((sub_nonneg.mpr (W.lower h)).trans (W.quadratic_interpolation hv))
  | split ne _ _ left right =>
    rcases bisect_cover _ ne hp with h | h
    · exact left h
    · exact right h

theorem simplex_of_cover (cover : SimplexCover) : SimplexTest := by
  intro x hx hn hs ht M hm
  have hp : Antitone (fun i => x i ^ 2) := fun _ j h => pow_le_pow_left₀ (hx j) (hs h) 2
  obtain ⟨k, hk⟩ := roots_cover hp (fun _ => sq_nonneg _) hn ht
  have h := (cover k).sound hk M hm
  rwa [Q_eq x hx M, G_eq x hx, sub_nonneg, sub_nonneg] at h

end SquarePacking.HypercubePacking.Seven
