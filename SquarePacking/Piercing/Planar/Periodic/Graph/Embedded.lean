module

public import SquarePacking.Piercing.Planar.Periodic.Graph.Clearance
public import SquarePacking.Piercing.Planar.Periodic.Graph.NoCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Euler's inequality for selected Delaunay edges

The two sides of each edge have explicit representatives. If the triangle
is selected, use its barycentre. Otherwise use its unselected third vertex.
The segment from the midpoint lies in the open triangle except possibly at
its endpoints. A third vertex outside the container lies on no selected edge.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

def bary (a b c : Point 2) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c

theorem bary_cycle (a b c : Point 2) : bary a b c = bary b c a := by
  rw [bary, bary, add_assoc, add_comm ((1 / 3 : ℝ) • a)]

private theorem bary_path (a b c : Point 2) (u : ℝ) :
    (1 - u) • Ray.mid a b + u • bary a b c =
      ((3 - u) / 6) • a + ((3 - u) / 6) • b + (u / 3) • c := by
  funext i
  simp only [Ray.mid, bary, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vertex_path (a b c : Point 2) (u : ℝ) :
    (1 - u) • Ray.mid a b + u • c =
      ((1 - u) / 2) • a + ((1 - u) / 2) • b + u • c := by
  funext i
  simp only [Ray.mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {V E F : Type*} {P : PeriodicCover 2} {C : Set (Point 2)}

private theorem side_of_triangle (hw : Wide P) (hC : Convex ℝ C)
    (x : V → Point 2) (s t : E → V) (center : F → Point 2) (hx : ∀ v, x v ∈ C)
    (faces : ∀ {a b c : Point 2}, DTriangle P a b c → a ∈ C → b ∈ C → c ∈ C →
      ∃ i, center i = bary a b c)
    (edge : ∀ e, ∃ z, DTriangle P (x (s e)) (x (t e)) z)
    {a b c : Point 2} (f : DTriangle P a b c) (ha : a ∈ C) (hb : b ∈ C) :
    ∃ i, Ray.Side C x s t center a b i := by
  by_cases h : c ∈ C
  · obtain ⟨i, hi⟩ := faces f ha hb h
    refine ⟨some i, bary a b c, ?_, hi.symm, ?_⟩
    · unfold bary
      rw [turn_combination _ _ _ _ _ (by norm_num), show turn a b a = 0 by simp [turn],
        show turn a b b = 0 by simp [turn, mul_comm]]
      linarith only [f.pos]
    · intro u hu hu' d
      obtain ⟨w, g⟩ := edge d
      rw [bary_path]
      exact DTriangle.interior_clear hw f g (by linarith) (by linarith) (by linarith) (by ring)
  · refine ⟨none, c, f.pos, h, ?_⟩
    intro u hu hu' d
    rcases hu'.eq_or_lt with rfl | hlt
    · simp only [sub_self, zero_smul, zero_add, one_smul]
      exact fun hd => h (hC.segment_subset (hx _) (hx _) hd)
    obtain ⟨w, g⟩ := edge d
    rw [vertex_path]
    exact DTriangle.interior_clear hw f g (by linarith) (by linarith) hu (by ring)

/-- An oriented list of distinct selected edges and a list containing the
barycentre of each selected face satisfy the finite Euler inequality. -/
theorem embedded_euler [Fintype V] [Fintype E] [Fintype F] [Nonempty V]
    (hw : Wide P) (hC : Convex ℝ C) (hc : IsClosed C)
    (x : V → Point 2) (s t : E → V) (center : F → Point 2) (hx : ∀ v, x v ∈ C)
    (lt : ∀ e, siteKey (x (s e)) < siteKey (x (t e)))
    (inj : ∀ e d, x (s e) = x (s d) → x (t e) = x (t d) → e = d)
    (faces : ∀ {a b c : Point 2}, DTriangle P a b c → a ∈ C → b ∈ C → c ∈ C →
      ∃ i, center i = bary a b c)
    (edge : ∀ e, ∃ z, DTriangle P (x (s e)) (x (t e)) z) :
    1 + Fintype.card E ≤ Fintype.card V + Fintype.card F := by
  classical
  choose z left using fun e => edge e
  choose w right using fun e => (left e).opposite hw
  choose l hl using fun e =>
    side_of_triangle hw hC x s t center hx faces edge (left e) (hx _) (hx _)
  choose r hr using fun e =>
    side_of_triangle hw hC x s t center hx faces edge (right e) (hx _) (hx _)
  refine Ray.euler_of_sides x s t l r center hC hc hx ?_ hl hr
  intro e d hde hm
  rcases (left e).midpoint_edge (left d) hm with ⟨a, b⟩ | ⟨a, b⟩
  · exact hde (inj e d a b).symm
  · have he := lt e
    rw [a, b] at he
    exact he.not_ge (lt d).le

end SquarePacking.Piercing.Planar
