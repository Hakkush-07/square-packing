module

public import SquarePacking.HardyLittlewood.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From common rectangles to witnesses on a finer grid

A successful rectangle carries one radius for all its centers. The tests
only use the common intersection. Enlarging the radius by one fine step
allows a point on an edge to be replaced by a whole unit cell.
-/

@[expose] public section

namespace SquarePacking.HardyLittlewood

open CenteredMaximal.Recursive

/-- Each list is finite. The background can be specified by its maximal
runs of unit cells. The threshold is k / d. -/
structure Period where
  w : ℤ
  h : ℤ
  atoms : List Site
  bg : List Site
  k : ℤ
  d : ℤ

namespace Period

variable (p : Period)

def area := p.w * p.h
def price := cost (cells p.bg) + cost (cells p.atoms)

/-- Background cells fully inside the common rectangle, plus all atoms in
its closure. The two extra endpoints apply to the atoms alone. -/
def collected (l u b v : ℤ) :=
  score p.w p.h (cells p.bg) l u b v +
  score p.w p.h (cells p.atoms) l (u + 1) b (v + 1)

/-- The external programs partition a period into rectangles with integer
endpoints, allowing the choice of a different radius for each rectangle. -/
def Covered (x y : ℤ) : Prop :=
  1 ≤ mass p.w p.h (cells p.bg) (x, y) ∨
  ∃ l u b v r : ℤ, l ≤ x ∧ x < u ∧ b ≤ y ∧ y < v ∧
    0 < r ∧ r ≤ p.w + p.h ∧ u - r ≤ l + r ∧ v - r ≤ b + r ∧
    p.k * 4 * r ^ 2 ≤ p.d * p.collected (u - r) (l + r) (v - r) (b + r)

/-- Hypotheses on a single finite period, with no real-variable assumptions. -/
structure Checked : Prop where
  width : 0 < p.w
  height : 0 < p.h
  num : 0 < p.k
  den : 0 < p.d
  base : Inside p.w p.h p.bg
  points : Inside p.w p.h p.atoms
  cover : ∀ x y : ℤ, 0 ≤ x → x < p.w → 0 ≤ y → y < p.h → p.Covered x y

/-- Give each paid cell a q by q background, then put any excess at its
lower left. Each atom goes into a single fine cell. -/
def refineGrid (q m : ℤ) : List Block :=
  tiles p.bg q q 1 ++ tiles p.bg q 1 (m - q ^ 2) ++ tiles p.atoms q 1 m

theorem refined_cost (q m : ℤ) : cost (p.refineGrid q m) = m * p.price := by
  have join (a b : List Block) : cost (a ++ b) = cost a + cost b := by
    simp [cost]
  rw [refineGrid, join, join, tile_cost, tile_cost, tile_cost, price]
  ring

variable {p} {q m : ℤ}

theorem refined_valid (c : p.Checked) (hq : 0 < q) (hm : q ^ 2 ≤ m) :
    valid (q * p.w) (q * p.h) (p.refineGrid q m) := by
  have a := tiles_valid c.base hq hq le_rfl (by decide : (0 : ℤ) ≤ 1)
  have b := tiles_valid c.base hq (by decide : (0 : ℤ) < 1) hq (sub_nonneg.mpr hm)
  have d := tiles_valid c.points hq (by decide : (0 : ℤ) < 1) hq ((sq_nonneg q).trans hm)
  simp only [refineGrid, valid, List.all_append, Bool.and_eq_true] at a b d ⊢
  exact ⟨⟨a, b⟩, d⟩

private theorem paid (c : p.Checked) (hq : 0 < q) (hm : q ^ 2 ≤ m) {x y : ℤ}
    (pay : 1 ≤ mass p.w p.h (cells p.bg) (x / q, y / q)) :
    1 ≤ mass (q * p.w) (q * p.h) (p.refineGrid q m) (x, y) := by
  rw [← grid_mass p.bg hq c.width c.height] at pay
  have b := tiles_valid c.base hq (by decide : (0 : ℤ) < 1) hq (sub_nonneg.mpr hm)
  have d := tiles_valid c.points hq (by decide : (0 : ℤ) < 1) hq ((sq_nonneg q).trans hm)
  have join (a b : List Block) :
      mass (q * p.w) (q * p.h) (a ++ b) (x, y) =
        mass (q * p.w) (q * p.h) a (x, y) + mass (q * p.w) (q * p.h) b (x, y) := by
    simp [mass]
  rw [refineGrid, join, join]
  exact (pay.trans (le_add_of_nonneg_right (mass_nonneg b _))).trans
    (le_add_of_nonneg_right (mass_nonneg d _))

/-- A background site on the upper boundary need not contribute. Compare
its point part with the smaller, half-open rectangle. -/
private theorem refined_score (c : p.Checked) (hq : 0 < q) (hm : q ^ 2 ≤ m)
    {l u b v L U B V : ℤ} (lx : l ≤ u) (ly : b ≤ v)
    (hl : L ≤ q * l) (hu : q * u + 1 ≤ U) (hb : B ≤ q * b) (hv : q * v + 1 ≤ V) :
    m * p.collected l u b v ≤
      score (q * p.w) (q * p.h) (p.refineGrid q m) L U B V := by
  have hw := mul_pos hq c.width
  have hh := mul_pos hq c.height
  have xl := (Int.mul_le_mul_left hq).mpr lx
  have yl := (Int.mul_le_mul_left hq).mpr ly
  have a := tiles_valid c.base hq hq le_rfl (by decide : (0 : ℤ) ≤ 1)
  have b' := tiles_valid c.base hq (by decide : (0 : ℤ) < 1) hq (sub_nonneg.mpr hm)
  have d := tiles_valid c.points hq (by decide : (0 : ℤ) < 1) hq ((sq_nonneg q).trans hm)
  have base : valid p.w p.h (cells p.bg) := by
    simpa [cells] using tiles_valid c.base (q := 1) (s := 1) (k := 1)
      (by decide) (by decide) le_rfl (by decide)
  have extra := score_mono c.width c.height base (le_refl l) (show u ≤ u + 1 by omega)
    (le_refl b) (show v ≤ v + 1 by omega) lx ly
  have join (as bs : List Block) :
      score (q * p.w) (q * p.h) (as ++ bs) L U B V =
      score (q * p.w) (q * p.h) as L U B V + score (q * p.w) (q * p.h) bs L U B V := by
    simp [score]
  rw [refineGrid, join, join]
  refine le_trans ?_ (add_le_add (add_le_add
    (score_mono hw hh a hl (show q * u ≤ U by omega) hb (show q * v ≤ V by omega) xl yl)
    (score_mono hw hh b' hl hu hb hv (by omega) (by omega)))
    (score_mono hw hh d hl hu hb hv (by omega) (by omega)))
  rw [grid_score _ hq, point_score c.base hq c.width c.height,
    point_score c.points hq c.width c.height, collected]
  linarith only [mul_le_mul_of_nonneg_left extra (sub_nonneg.mpr hm)]

private theorem interval {x l u : ℤ} (hq : 0 < q) (r : ℤ)
    (lo : l ≤ x / q) (hi : x / q < u) :
    x + 1 - (q * r + 1) ≤ q * (u - r) ∧ q * (l + r) + 1 ≤ x + (q * r + 1) := by
  have a := Int.mul_le_of_le_ediv hq lo
  have b := (Int.ediv_lt_iff_lt_mul hq).mp hi
  rw [mul_comm] at a b
  rw [mul_sub, mul_add]
  omega

private theorem margin {k d r s z : ℤ} (c : p.Checked) (hq : 0 < q) (hm : q ^ 2 ≤ m)
    (hk : 0 < k) (hd : 0 < d) (hr : 0 < r)
    (gap : k * (q + 1) ^ 2 * p.d < d * m * p.k) (hit : p.k * 4 * r ^ 2 ≤ p.d * s) (hz : m * s ≤ z) :
    k * 4 * (q * r + 1) ^ 2 < d * z := by
  have hsq : (q * r + 1) ^ 2 ≤ (q + 1) ^ 2 * r ^ 2 := by
    rw [← mul_pow, add_mul, one_mul]
    gcongr
    omega
  apply (Int.mul_lt_mul_left c.den).mp
  calc
    _ ≤ p.d * (k * 4 * ((q + 1) ^ 2 * r ^ 2)) := by have := c.den; gcongr
    _ = k * (q + 1) ^ 2 * p.d * (4 * r ^ 2) := by ring
    _ < d * m * p.k * (4 * r ^ 2) := mul_lt_mul_of_pos_right gap (by positivity)
    _ = d * m * (p.k * 4 * r ^ 2) := by ring
    _ ≤ d * m * (p.d * s) := mul_le_mul_of_nonneg_left hit
      (mul_nonneg hd.le ((sq_nonneg q).trans hm))
    _ = p.d * (d * (m * s)) := by ring
    _ ≤ p.d * (d * z) := by have := c.den; gcongr

/-- One certified rectangle supplies a common square for every fine cell
inside it. The closed atom test costs only one extra step in radius. -/
theorem refined_hit (c : p.Checked) (hq : 0 < q) (hm : q ^ 2 ≤ m)
    {k d : ℤ} (hk : 0 < k) (hd : 0 < d) (gap : k * (q + 1) ^ 2 * p.d < d * m * p.k)
    (x y : ℤ) (hx : 0 ≤ x) (hu : x < q * p.w) (hy : 0 ≤ y) (hv : y < q * p.h) :
    1 ≤ mass (q * p.w) (q * p.h) (p.refineGrid q m) (x, y) ∨
      ∃ R : ℤ, 0 < R ∧ R ≤ 4 * (q * p.w + q * p.h) ∧
        k * 4 * R ^ 2 < d * score (q * p.w) (q * p.h) (p.refineGrid q m)
          (x + 1 - R) (x + R) (y + 1 - R) (y + R) := by
  rcases c.cover (x / q) (y / q) (Int.ediv_nonneg hx hq.le)
    ((Int.ediv_lt_iff_lt_mul hq).mpr (by rwa [mul_comm]))
    (Int.ediv_nonneg hy hq.le) ((Int.ediv_lt_iff_lt_mul hq).mpr (by rwa [mul_comm]))
    with pay | ⟨l, u, b, v, r, lo, hi, bot, top, hr, cap, lx, ly, hit⟩
  · exact Or.inl (paid c hq hm pay)
  have pos := mul_pos hq hr
  have bound := (Int.mul_le_mul_left hq).mpr cap
  rw [mul_add] at bound
  obtain ⟨hl, hu'⟩ := interval hq r lo hi
  obtain ⟨hb, hv'⟩ := interval hq r bot top
  exact Or.inr ⟨q * r + 1, by omega, by omega,
    margin c hq hm hk hd hr gap hit (refined_score c hq hm lx ly hl hu' hb hv')⟩

end Period
end SquarePacking.HardyLittlewood
