module

public import CenteredMaximal.Recursive.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A unit cell and an atom at its lower left corner

The certificate uses integer coordinates. A half-open rectangle counts cells,
whereas a closed rectangle also counts atoms on its upper and right edges.
Refine by q and replace a site by a square of side s, either q or one.
-/

@[expose] public section

namespace SquarePacking.HardyLittlewood

open CenteredMaximal.Recursive

/-- An integer site in a period. Background sites carry mass on a unit cell.
Atomic sites carry their mass at the indicated vertex. -/
structure Site where
  x : ℤ
  y : ℤ
  weight : ℤ

def Inside (w h : ℤ) (ps : List Site) : Prop :=
  ∀ p ∈ ps, 0 ≤ p.x ∧ p.x < w ∧ 0 ≤ p.y ∧ p.y < h ∧ 0 ≤ p.weight

def tiles (ps : List Site) (q s k : ℤ) : List Block :=
  ps.map fun p ↦ ⟨q * p.x, q * p.x + s, q * p.y, q * p.y + s, k * p.weight⟩

def cells (ps : List Site) := tiles ps 1 1 1

variable {q s k w h : ℤ} {ps : List Site}

theorem tiles_valid (hp : Inside w h ps) (hq : 0 < q) (hs : 0 < s) (hsq : s ≤ q)
    (hk : 0 ≤ k) : valid (q * w) (q * h) (tiles ps q s k) := by
  simp only [valid, List.all_eq_true, tiles, List.mem_map, decide_eq_true_eq]
  rintro _ ⟨p, hp', rfl⟩
  obtain ⟨a, b, c, d, e⟩ := hp p hp'
  have upper {x W : ℤ} (hx : x < W) : q * x + s ≤ q * W := by
    have := (Int.mul_le_mul_left hq).mpr (show x + 1 ≤ W by omega)
    rw [mul_add, mul_one] at this
    omega
  exact ⟨mul_nonneg hq.le a, le_add_of_nonneg_right hs.le, upper b,
    mul_nonneg hq.le c, le_add_of_nonneg_right hs.le, upper d, mul_nonneg hk e⟩

theorem tile_cost (ps : List Site) (q s k : ℤ) :
    cost (tiles ps q s k) = k * s ^ 2 * cost (cells ps) := by
  induction ps with
  | nil => simp [tiles, cells, cost]
  | cons p ps ih =>
    simp only [cells, tiles, cost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- The periodic primitive also rescales at negative arguments. -/
private theorem prim_at (hq : 0 < q) (hs : 0 < s) (hsq : s ≤ q) (w i x : ℤ) :
    prim (q * w) (q * i) (q * i + s) (q * x) = s * prim w i (i + 1) x := by
  simp only [prim, Int.mul_ediv_mul_of_pos _ _ hq, Int.mul_emod_mul_of_pos _ _ hq,
    add_sub_cancel_left]
  rcases le_or_gt (x % w) i with a|a
  · rw [max_eq_left (sub_nonpos.mpr ((Int.mul_le_mul_left hq).mpr a)),
      max_eq_left (sub_nonpos.mpr a), min_eq_right hs.le, min_eq_right (by decide : (0 : ℤ) ≤ 1)]
    ring
  · have b := (Int.mul_le_mul_left hq).mpr (show i + 1 ≤ x % w by omega)
    rw [mul_add, mul_one] at b
    rw [min_eq_left (le_max_of_le_right (show s ≤ q * (x % w) - q * i by omega)),
      min_eq_left (le_max_of_le_right (show 1 ≤ x % w - i by omega))]
    ring

/-- All subcells of a coarse cell see the same background. -/
private theorem step_at (hq : 0 < q) (hw : 0 < w) (x i : ℤ) :
    step (q * w) (q * i) (q * i + q) x = step w i (i + 1) (x / q) := by
  have hq' := Int.emod_lt_of_pos x hq
  have h₀ := Int.emod_nonneg x hq.ne'
  have eq : x % (q * w) = q * ((x / q) % w) + x % q := by
    have a := Int.emod_nonneg (x / q) hw.ne'
    have b := (Int.mul_le_mul_left hq).mpr
      (show (x / q) % w + 1 ≤ w by have := Int.emod_lt_of_pos (x / q) hw; omega)
    rw [mul_add, mul_one] at b
    have e : x = q * ((x / q) % w) + x % q + (q * w) * (x / q / w) := by
      linear_combination -(Int.emod_add_mul_ediv x q) - q * (Int.emod_add_mul_ediv (x / q) w)
    conv => lhs; arg 1; rw [e]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]
  unfold step
  rw [eq]
  split_ifs with a b b
  · rfl
  · have u := (Int.mul_lt_mul_left hq).mp
      (show q * i < q * ((x / q) % w + 1) by rw [mul_add, mul_one]; omega)
    have v := (Int.mul_lt_mul_left hq).mp
      (show q * ((x / q) % w) < q * (i + 1) by rw [mul_add, mul_one]; omega)
    omega
  · rw [show (x / q) % w = i by omega] at a
    omega
  · rfl

theorem grid_mass (ps : List Site) (hq : 0 < q) (hw : 0 < w) (hh : 0 < h) (x y : ℤ) :
    mass (q * w) (q * h) (tiles ps q q 1) (x, y) = mass w h (cells ps) (x / q, y / q) := by
  simp only [mass, tiles, cells, List.map_map, Function.comp_def, one_mul,
    step_at hq hw, step_at hq hh]

theorem grid_score (ps : List Site) (hq : 0 < q) (w h l r b t : ℤ) :
    score (q * w) (q * h) (tiles ps q q 1) (q * l) (q * r) (q * b) (q * t) =
      q ^ 2 * score w h (cells ps) l r b t := by
  induction ps with
  | nil => simp [score, tiles, cells]
  | cons p ps ih =>
    simp only [score, cells, tiles, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [spanMass, prim_at hq hq le_rfl, one_mul]
    ring

/-- An atom at the upper endpoint contributes one more subcell than a
background interval. This identity includes atoms on the seam of a period. -/
private theorem point_span (hq : 0 < q) (hw : 0 < w) {i : ℤ} (hi : 0 ≤ i) (hi' : i < w)
    (l r : ℤ) :
    spanMass (q * w) (q * i) (q * i + 1) (q * l) (q * r + 1) = spanMass w i (i + 1) l (r + 1) := by
  have h1 : 1 ≤ q := hq
  have bound := (Int.mul_le_mul_left hq).mpr (show i + 1 ≤ w by omega)
  rw [mul_add, mul_one] at bound
  have eq : step (q * w) (q * i) (q * i + 1) (q * r) = step w i (i + 1) r := by
    simp only [step, Int.mul_emod_mul_of_pos _ _ hq, Int.mul_le_mul_left hq,
      show q * (r % w) < q * i + 1 ↔ r % w ≤ i from
        (show q * (r % w) < q * i + 1 ↔ q * (r % w) ≤ q * i by omega).trans
          (Int.mul_le_mul_left hq),
      show r % w < i + 1 ↔ r % w ≤ i by omega]
  rw [spanMass, spanMass,
    sub_eq_iff_eq_add.mp (prim_step (x := q * r) (b := q * i + 1) (mul_pos hq hw)
      (mul_nonneg hq.le hi) (by omega) (by omega)),
    sub_eq_iff_eq_add.mp (prim_step (x := r) (b := i + 1) hw hi (by omega) (by omega)), eq,
    prim_at hq (by decide : (0 : ℤ) < 1) h1, prim_at hq (by decide : (0 : ℤ) < 1) h1,
    one_mul, one_mul]

theorem point_score (hp : Inside w h ps) (hq : 0 < q) (hw : 0 < w) (hh : 0 < h)
    (k l r b t : ℤ) :
    score (q * w) (q * h) (tiles ps q 1 k) (q * l) (q * r + 1) (q * b) (q * t + 1) =
      k * score w h (cells ps) l (r + 1) b (t + 1) := by
  induction ps with
  | nil => simp [score, tiles, cells]
  | cons p ps ih =>
    obtain ⟨a, c, e, f, _⟩ := hp p (by simp)
    have tail := ih (fun i hi ↦ hp i (by simp [hi]))
    simp only [score, cells, tiles, List.map_cons, List.sum_cons] at tail ⊢
    rw [tail, point_span hq hw a c, point_span hq hh e f]
    simp only [one_mul]
    ring

end SquarePacking.HardyLittlewood
