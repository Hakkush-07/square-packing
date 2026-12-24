module

public import SquarePacking.Finite.SixDeletions.Trapezoids
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite tests for piecewise affine selectors

On a subinterval two fixed points of the tile bracket the selector at
both endpoints. The same points work throughout. The additional cut is
the moving normal, where the extremizing corners change.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Replay

def normal (b : Bool) (z : ℝ) : Point := if b then (-z, 1) else (1, z)

def dot (p v : Point) := p.1 * v.1 + p.2 * v.2

def knots (i : Fin 7) : ℝ := ![-1, -7/20, -2/20, 0, 2/20, 7/20, 1] i

private theorem locate {z : ℝ} (h : z ∈ Icc (-1) 1) :
    ∃ i : Fin 6, z ∈ Icc (knots i.castSucc) (knots i.succ) := by
  rcases le_total z (-7/20) with a | a
  · exact ⟨0, h.1, a⟩
  rcases le_total z (-2/20) with b | b
  · exact ⟨1, a, b⟩
  rcases le_total z 0 with c | c
  · exact ⟨2, b, c⟩
  rcases le_total z (2/20) with d | d
  · exact ⟨3, c, d⟩
  rcases le_total z (7/20) with e | e
  · exact ⟨4, d, e⟩
  exact ⟨5, e, h.2⟩

structure Ray (v : Point) where
  sector : Bool
  piece : Fin 6
  z : ℝ
  factor : ℝ
  inside : z ∈ Icc (knots piece.castSucc) (knots piece.succ)
  eq : v = factor • normal sector z

theorem ray_exists (v : Point) : Nonempty (Ray v) := by
  have ratio {a b : ℝ} (h : |a| ≤ |b|) (hb : b ≠ 0) : a / b ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hb)).mpr h
  rcases le_total |v.2| |v.1| with h | h
  · by_cases hv : v.1 = 0
    · have hy : v.2 = 0 := by simpa [hv] using h
      obtain ⟨i, hi⟩ := locate (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
      exact ⟨false, i, 0, 0, hi, by ext <;> simp [hv, hy]⟩
    obtain ⟨i, hi⟩ := locate (ratio h hv)
    exact ⟨false, i, _, v.1, hi, by ext <;> simp [normal, mul_div_cancel₀ _ hv]⟩
  · by_cases hv : v.2 = 0
    · have hx : v.1 = 0 := by simpa [hv] using h
      obtain ⟨i, hi⟩ := locate (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
      exact ⟨true, i, 0, 0, hi, by ext <;> simp [hv, hx]⟩
    obtain ⟨i, hi⟩ := locate (ratio (a := -v.1) (by simpa using h : |-v.1| ≤ |v.2|) hv)
    exact ⟨true, i, _, v.2, hi, by ext <;> simp [normal, mul_div_cancel₀ _ hv]⟩

/-- The twelve signed integers of a selector image, in file order. -/
structure Tag where
  weight : ℕ
  sample : Fin 12 → ℤ
  /-- Projection coordinates use a common denominator, which may differ by board. -/
  units : ℕ := scale

/-- Number the 24 signed rays counterclockwise, starting at (20,-20).
Reflections reverse this order. This decoder uses indices, independently
of the Python expansion by lookup of signed normal vectors. The scaled
board edge is a multiple of 20. -/
def Tag.image (seed : Tag) (edge : ℕ) (swap x y : Bool) : Tag :=
  { seed with sample := fun i =>
    let z := (#[-20, -7, -2, 0, 2, 7] : Array ℤ)[i.val % 6]!
    let (p, q) := if i.val < 6 then (20, z) else (-z, 20)
    let shift := ((if x then p else 0) + (if y then q else 0)) *
      ((edge / 20 : ℕ) : ℤ)
    let j := if x then (42 - i.val) % 24 else i.val
    let j := if y then (30 - j) % 24 else j
    let j := if swap then (36 - j) % 24 else j
    let v := seed.sample ⟨j % 12, Nat.mod_lt _ (by decide)⟩
    (if j < 12 then v else -v) + shift }

def Tag.atKnot (t : Tag) (b : Bool) (i : Fin 7) : ℝ :=
  let j := i.val + if b then 6 else 0
  let raw := if hj : j < 12 then t.sample ⟨j, hj⟩ else -t.sample 0
  (raw : ℝ) / t.units

def Tag.coeff (t : Tag) (b : Bool) (i : Fin 6) : Point :=
  let a := knots i.castSucc
  let v := t.atKnot b i.castSucc
  let slope := (t.atKnot b i.succ - v) / (knots i.succ - a)
  (v - a * slope, slope)

theorem Tag.endpoints (t : Tag) (b : Bool) (i : Fin 6) :
    dot (t.coeff b i) (1, knots i.castSucc) = t.atKnot b i.castSucc ∧
    dot (t.coeff b i) (1, knots i.succ) = t.atKnot b i.succ := by
  have nz : knots i.succ - knots i.castSucc ≠ 0 := by
    fin_cases i <;> norm_num [knots, Fin.castSucc, Fin.succ]
  simp only [coeff, dot, mul_one]
  constructor
  · ring
  · rw [show ∀ a m x y : ℝ, a - x*m + m*y = a + m*(y-x) by intros; ring,
      div_mul_cancel₀ _ nz]
    ring

def Tag.value (t : Tag) (v : Point) :=
  let d := Classical.choice (ray_exists v)
  d.factor * dot (t.coeff d.sector d.piece) (1, d.z)

def bracket (p q c : Point) (u : Bool) (z : ℝ) : Prop :=
  dot c (1, z) ∈ Icc (dot p (normal u z)) (dot q (normal u z))

def Piece (r : Pose) (c : Point) (u : Bool) (a b : ℝ) : Prop :=
  ∃ p ∈ r.tile, ∃ q ∈ r.tile, bracket p q c u a ∧ bracket p q c u b

def Tag.passes (t : Tag) (r : Pose) : Prop :=
  ∀ (u : Bool) (i : Fin 6), ∃ z ∈ Icc (knots i.castSucc) (knots i.succ),
    Piece r (t.coeff u i) u (knots i.castSucc) z ∧ Piece r (t.coeff u i) u z (knots i.succ)

private theorem affine {a b x m n : ℝ} (hx : x ∈ Icc a b)
    (ha : 0 ≤ m + n * a) (hb : 0 ≤ m + n * b) : 0 ≤ m + n * x := by
  rcases le_total 0 n with h | h
  · linarith [mul_le_mul_of_nonneg_left hx.1 h]
  · linarith [mul_le_mul_of_nonpos_left hx.2 h]

private theorem between {p q c : Point} {u : Bool} {a b x : ℝ} (hx : x ∈ Icc a b)
    (ha : bracket p q c u a) (hb : bracket p q c u b) : bracket p q c u x := by
  cases u <;> simp [bracket, normal, dot] at ha hb ⊢
  · constructor
    · linarith [affine (m := c.1 - p.1) (n := c.2 - p.2) hx (by linarith) (by linarith)]
    · linarith [affine (m := q.1 - c.1) (n := q.2 - c.2) hx (by linarith) (by linarith)]
  · constructor
    · linarith [affine (m := c.1 - p.2) (n := c.2 + p.1) hx (by linarith) (by linarith)]
    · linarith [affine (m := q.2 - c.1) (n := -q.1 - c.2) hx (by linarith) (by linarith)]

private theorem on_ray {t : Tag} {r : Pose} (h : t.passes r) {v : Point} (d : Ray v) :
    ∃ p ∈ r.tile, ∃ q ∈ r.tile, bracket p q (t.coeff d.sector d.piece) d.sector d.z := by
  obtain ⟨z, _, lo, hi⟩ := h d.sector d.piece
  rcases le_total d.z z with l | l
  · obtain ⟨p, hp, q, hq, ha, hb⟩ := lo
    exact ⟨_, hp, _, hq, between ⟨d.inside.1, l⟩ ha hb⟩
  obtain ⟨p, hp, q, hq, ha, hb⟩ := hi
  exact ⟨_, hp, _, hq, between ⟨l, d.inside.2⟩ ha hb⟩

theorem Tag.matches {t : Tag} {q : UnitSquare} (h : t.passes (read q)) :
    Selector.matchesProjections t.value q := by
  intro v
  let d := Classical.choice (ray_exists v)
  obtain ⟨p, hp, r, hr, lo, hi⟩ := on_ray h d
  have eq (x : Point) : x.1 * v.1 + x.2 * v.2 = d.factor * dot x (normal d.sector d.z) := by
    calc
      _ = dot x (d.factor • normal d.sector d.z) := congrArg (dot x) d.eq
      _ = _ := by simp [dot]; ring
  rcases le_total 0 d.factor with hs | hs
  · exact ⟨⟨p, hp, (eq p).trans_le (mul_le_mul_of_nonneg_left lo hs)⟩,
      r, hr, (mul_le_mul_of_nonneg_left hi hs).trans_eq (eq r).symm⟩
  exact ⟨⟨r, hr, (eq r).trans_le (mul_le_mul_of_nonpos_left hi hs)⟩,
    p, hp, (mul_le_mul_of_nonpos_left lo hs).trans_eq (eq p).symm⟩

def Tag.selector (t : Tag) : Selector :=
  Selector.directional t.value (Nat.cast_nonneg t.weight)

/-- The same paid subset can be used with a line estimate on any board. -/
theorem Tag.paid_le {n : ℕ} {t : Fin n → Tag} {q : UnitSquare} {paid : Finset (Fin n)}
    (ok : ∀ i ∈ paid, (t i).passes (read q)) :
    ∑ i ∈ paid, ((t i).weight : ℝ) ≤ ∑ i, (t i).selector.charge q := by
  classical
  have pos (i) : 0 ≤ (t i).selector.charge q := by
    unfold Selector.charge
    split
    · exact (t i).selector.nonneg
    exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ paid)
    fun i _ _ => pos i)
  refine Finset.sum_le_sum fun i hi => ?_
  have accept : (t i).selector.accepts q := Tag.matches (ok i hi)
  rw [Selector.charge, ite_eq_left accept]
  exact le_rfl

end Replay

end SquarePacking.Finite.SixDeletions
