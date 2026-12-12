module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Circle
public import SquarePacking.Piercing.Planar.Periodic.Graph.EdgeFlow
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed ray counts on disjoint segments

The downward ray from a test point counts a directed edge with its horizontal
orientation. Comparing two such rays gives a difference of upward ray counts
at the endpoints. The two tests use complementary conventions at a vertical
alignment, so even vertical segments need no perturbation.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar.Ray

open HypercubePacking

/-- Downward ray from `p`. The horizontal projection of the edge includes its
left endpoint and excludes its right endpoint. -/
def down (a b p : Point 2) : ℝ :=
  (if a 0 ≤ p 0 ∧ p 0 < b 0 ∧ 0 < turn a b p then 1 else 0) -
    (if b 0 ≤ p 0 ∧ p 0 < a 0 ∧ turn a b p < 0 then 1 else 0)

/-- Upward ray from `a`. Here the horizontal interval is open on the left
and closed on the right. Right-to-left crossings have positive sign. -/
def up (p q a : Point 2) : ℝ :=
  (if q 0 < a 0 ∧ a 0 ≤ p 0 ∧ 0 < turn p q a then 1 else 0) -
    (if p 0 < a 0 ∧ a 0 ≤ q 0 ∧ turn p q a < 0 then 1 else 0)

variable {a b p q : Point 2}

private def vertical : Point 2 := ![0, 1]

/-- If both endpoints lie strictly below a separating level, the sign of
the turn is determined by the functional on the vertical direction. -/
private theorem above (g : StrongDual ℝ (Point 2))
    (ha : g a < g p) (hb : g b < g p)
    (hl : a 0 ≤ p 0) (hr : p 0 ≤ b 0) (hlt : a 0 < b 0) :
    0 < turn a b p * g vertical := by
  have he : turn a b p • vertical =
      (b 0 - p 0) • (p - a) + (p 0 - a 0) • (p - b) := by
    funext i
    fin_cases i <;> simp [vertical, turn] <;> ring
  rw [← smul_eq_mul, ← map_smul, he, map_add, map_smul, map_smul, map_sub, map_sub]
  simp only [smul_eq_mul]
  rcases hl.eq_or_lt with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h ▸ hlt)) (sub_pos.mpr ha))
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb.le))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ha.le))
      (mul_pos (sub_pos.mpr h) (sub_pos.mpr hb))

private theorem same_sign {u v : ℝ} (h : 0 < u * v) : 0 < u ↔ 0 < v := by
  rcases mul_pos_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
  · exact iff_of_true a b
  · exact iff_of_false (not_lt.mpr a.le) (not_lt.mpr b.le)

private def cut (a p : Point 2) : ℝ := if a 0 ≤ p 0 then 1 else 0

private theorem down_cut (g : StrongDual ℝ (Point 2)) (ha : g a < g p) (hb : g b < g p) :
    down a b p = if 0 < g vertical then cut a p - cut b p else 0 := by
  rcases le_or_gt (a 0) (p 0) with h | h <;> rcases le_or_gt (b 0) (p 0) with k | k
  · simp [down, cut, h, k, h.not_gt, k.not_gt]
  · have r := same_sign (above g ha hb h k.le (h.trans_lt k))
    simp [down, cut, h, k, k.not_ge, r]
  · have r := same_sign (above g hb ha k h.le (k.trans_lt h))
    rw [turn_swap b, neg_pos] at r
    simp [down, cut, h, k, h.not_ge, r]
    split <;> simp
  · simp [down, cut, h.not_ge, k.not_ge]

private theorem up_cut (g : StrongDual ℝ (Point 2)) (hp : g a < g p) (hq : g a < g q) :
    up p q a = if 0 < g vertical then cut a p - cut a q else 0 := by
  have hp' : (-g) p < (-g) a := by simpa
  have hq' : (-g) q < (-g) a := by simpa
  rcases le_or_gt (a 0) (p 0) with h | h <;> rcases le_or_gt (a 0) (q 0) with k | k
  · simp [up, cut, h, k, h.not_gt, k.not_gt]
  · have z := above (-g) hq' hp' k.le h (k.trans_le h)
    rw [turn_swap q, neg_apply, neg_mul_neg] at z
    simp [up, cut, h, k, k.not_ge, same_sign z]
  · have z := above (-g) hp' hq' h.le k (h.trans_le k)
    rw [neg_apply, mul_neg, ← neg_mul] at z
    have r := same_sign z
    rw [neg_pos] at r
    simp [up, cut, h, k, h.not_ge, r]
    split <;> simp
  · simp [up, cut, h.not_ge, k.not_ge]

/-- For separated segments the two differences count the same crossings. -/
theorem difference_of_separated (g : StrongDual ℝ (Point 2))
    (hap : g a < g p) (haq : g a < g q) (hbp : g b < g p) (hbq : g b < g q) :
    down a b p - down a b q = up p q a - up p q b := by
  rw [down_cut g hap hbp, down_cut g haq hbq, up_cut g hap haq, up_cut g hbp hbq]
  split <;> ring

private theorem compact (a b : Point 2) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- A closed segment between the two test points avoids the closed edge.
Strict separation gives the identity without any general position assumption. -/
theorem difference (h : Disjoint (segment ℝ a b) (segment ℝ p q)) :
    down a b p - down a b q = up p q a - up p q b := by
  obtain ⟨g, _, _, hab, hu, hpq⟩ := geometric_hahn_banach_compact_closed
    (convex_segment _ _) (compact a b) (convex_segment _ _) (compact p q).isClosed h
  have ha := (hab _ (left_mem_segment ℝ a b)).trans hu
  have hb := (hab _ (right_mem_segment ℝ a b)).trans hu
  have hp := hpq _ (left_mem_segment ℝ p q)
  have hq := hpq _ (right_mem_segment ℝ p q)
  exact difference_of_separated g (ha.trans hp) (ha.trans hq) (hb.trans hp) (hb.trans hq)

open EdgeFlow

variable {V E F : Type*}

/-- The coefficients seen by the downward ray from p. -/
def coeff (x : V → Point 2) (s t : E → V) (p : Point 2) (d : E) : ℝ :=
  down (x (s d)) (x (t d)) p

variable {x : V → Point 2} {s t : E → V}

/-- A ray based outside a closed convex container gives zero on all balanced flows. -/
theorem outside {C : Set (Point 2)} (hC : Convex ℝ C) (hc : IsClosed C)
    (hx : ∀ v, x v ∈ C) (hp : p ∉ C) : RayEq s t (coeff x s t p) 0 := by
  obtain ⟨g, _, hg, hl⟩ := geometric_hahn_banach_closed_point hC hc hp
  have ht (v : V) := (hg _ (hx v)).trans hl
  refine ⟨fun v => if 0 < g vertical then cut (x v) p else 0, fun d => ?_⟩
  simp only [coeff, Pi.zero_apply, sub_zero, down_cut g (ht _) (ht _)]
  split <;> simp

/-- Arithmetic midpoint of an edge. -/
def mid (a b : Point 2) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b

/-- Correct the count of a ray from p for the vertex terms incurred in
moving it to m. Off the crossed edge this gives the ordinary count at m. -/
private def adjusted (a b p m : Point 2) :=
  down a b p - (up p m a - up p m b)

private theorem adjusted_eq {m : Point 2} (h : Disjoint (segment ℝ a b) (segment ℝ m p)) :
    adjusted a b p m = down a b m := by
  rw [segment_symm ℝ m p] at h
  unfold adjusted
  linarith only [difference h]

/-- Approaching the midpoint from the left contributes one precisely when
the edge is directed to the right, with upward vertical edges breaking ties. -/
private theorem adjusted_left (hp : 0 < turn a b p) :
    adjusted a b p (mid a b) = if a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1 then 1 else 0 := by
  have ha : turn p (mid a b) a < 0 := by
    simp only [turn, mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith only [hp]
  have hb : 0 < turn p (mid a b) b := by
    simp only [turn, mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith only [hp]
  simp only [adjusted, down, up, hp, hp.not_gt, ha, ha.not_gt, hb, hb.not_gt, and_true,
    and_false, ite_false, sub_zero, zero_sub]
  have hm : mid a b 0 = (a 0 + b 0) / 2 := by simp [mid]; ring
  rcases lt_trichotomy (a 0) (b 0) with h | h | h
  · grind
  · rw [turn, ← h, sub_self, zero_mul, zero_sub] at hp
    rcases mul_neg_iff.mp (neg_pos.mp hp) with ⟨u,v⟩ | ⟨u,v⟩ <;> grind
  · grind

/-- A path may bend at the midpoint. Its net crossing contribution is
still one, even when the vertical rays lie on the edge itself. -/
private theorem adjusted_jump (hp : 0 < turn a b p) (hq : 0 < turn b a q) :
    adjusted a b p (mid a b) - adjusted a b q (mid a b) = 1 := by
  have opposite : adjusted a b q (mid a b) = -adjusted b a q (mid b a) := by
    rw [show mid b a = mid a b from add_comm _ _]
    unfold adjusted down
    simp only [turn_swap b a q, neg_pos, neg_neg_iff_pos]
    ring
  rw [opposite, adjusted_left hp, adjusted_left hq]
  have hn : a 0 = b 0 → a 1 ≠ b 1 := by
    intro i j
    simp [turn, i, j] at hp
  grind

/-- A point on the left side of an oriented edge represents either a
selected face or the exterior. The path from the midpoint into that side
is clear of every edge as soon as it leaves the midpoint. -/
def Side (C : Set (Point 2)) (x : V → Point 2) (s t : E → V) (center : F → Point 2)
    (a b : Point 2) (i : Option F) : Prop :=
  ∃ p, 0 < turn a b p ∧ (match i with
      | some k => p = center k
      | none => p ∉ C) ∧
    ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ d, (1-u) • mid a b + u • p ∉ segment ℝ (x (s d)) (x (t d))

private theorem side_ray {C : Set (Point 2)} (hC : Convex ℝ C) (hc : IsClosed C)
    (hx : ∀ v, x v ∈ C) {center : F → Point 2} {i : Option F}
    (h : Side C x s t center a b i) :
    ∃ p, 0 < turn a b p ∧
      RayEq s t (fun d => adjusted (x (s d)) (x (t d)) p (mid a b))
        (value (fun k => coeff x s t (center k)) i) ∧
      ∀ d, mid a b ∉ segment ℝ (x (s d)) (x (t d)) →
        adjusted (x (s d)) (x (t d)) p (mid a b) = down (x (s d)) (x (t d)) (mid a b) := by
  obtain ⟨p, hp, hi, stay⟩ := h
  refine ⟨p, hp, ?_, ?_⟩
  · have eq : RayEq s t (fun d => adjusted (x (s d)) (x (t d)) p (mid a b)) (coeff x s t p) := by
      refine ⟨fun v => -up p (mid a b) (x v), fun d => ?_⟩
      unfold adjusted coeff
      ring
    cases i with
    | none => exact eq.trans (outside hC hc hx hi)
    | some k =>
      change p = center k at hi
      subst p
      exact eq
  · intro d hm
    apply adjusted_eq
    rw [segment_eq_image ℝ (mid a b) p, Set.disjoint_left]
    rintro _ hd ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with h | h
    · subst u
      exact hm (by simpa using hd)
    · exact stay u h hu.2 d hd

/-- Euler's bound for the selected graph. A face needs one representative
point, for instance its barycentre. On a side whose triangle is not selected,
one may instead use its unselected vertex outside the container. -/
theorem euler_of_sides [Fintype V] [Nonempty V] [Fintype E] [Fintype F]
    (x : V → Point 2) (s t : E → V) (l r : E → Option F) (center : F → Point 2)
    {C : Set (Point 2)} (hC : Convex ℝ C) (hc : IsClosed C) (hx : ∀ v, x v ∈ C)
    (hm : ∀ e d, d ≠ e → mid (x (s e)) (x (t e)) ∉ segment ℝ (x (s d)) (x (t d)))
    (hl : ∀ e, Side C x s t center (x (s e)) (x (t e)) (l e))
    (hr : ∀ e, Side C x s t center (x (t e)) (x (s e)) (r e)) :
    1 + Fintype.card E ≤ Fintype.card V + Fintype.card F := by
  classical
  apply euler_of_rays s t l r (fun i => coeff x s t (center i))
  intro e
  obtain ⟨p, hp, left, lp⟩ := side_ray hC hc hx (hl e)
  obtain ⟨q, hq, right, rq⟩ := side_ray hC hc hx (hr e)
  rw [show mid (x (t e)) (x (s e)) = mid (x (s e)) (x (t e)) from add_comm _ _] at right rq
  refine ⟨_, _, left, right, fun d => ?_⟩
  by_cases he : d = e
  · subst d
    simp only [↓reduceIte]
    exact adjusted_jump hp hq
  · simp only [he, ↓reduceIte, lp d (hm e d he), rq d (hm e d he), sub_self]

end SquarePacking.Piercing.Planar.Ray
