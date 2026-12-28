module

public import SquarePacking.WastedSpace.CompressionAngles.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A shared end block indexed by one rectangular array -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

/-- The common region at the bottom of either strip. -/
def roof (w r z : ℝ) : Set Point := {x | 0 < x.1 ∧ x.1 < w ∧ 0 < x.2 ∧ x.2 < r + z * x.1}

/-- The width left over after P main columns is divided between the two cuts.
The slope in the sheared coordinate is p + h. -/
structure Block where
  M : ℕ
  P : ℕ
  w : ℝ
  r : ℝ
  z : ℝ
  p : ℝ
  h : ℝ
  f : ℝ
  q : ℝ
  d : ℝ
  a : ℝ
  α : ℝ
  zp : 0 < z
  pp : 0 < p
  hp : 0 < h
  fnn : 0 ≤ f
  fl : f < 1
  qp : 0 < q
  ap : 0 < a
  cos : Real.cos α = a
  sin : Real.sin α = p * a
  loss : a + q = 1
  spacing : (1 + p ^ 2) * a = d
  gap : d - 1 = q * d
  slope : (p + h) * z = q ^ 2
  width : w = P + (p + h) * (M + 1) + (d - 1) + f
  low : M * a + p ≤ r
  high : r + z * w ≤ M

namespace Block

variable (B : Block)

def middle : Set Point :=
  {x | x ∈ roof B.w B.r B.z ∧ B.p * (B.M - x.2) < x.1 ∧
    x.1 < B.w - B.f - B.h * (B.M - x.2)}

private def start (i : ℕ) := ⌊(i * B.d * B.z) / B.q⌋₊

private def tilted (i j : ℕ) : UnitSquare :=
  let y := B.start i + ((j : ℝ) - B.start i) * B.a
  tileAt B.α (B.p * (B.M - y) + i * B.d) y

private def upright (i j : ℕ) : UnitSquare :=
  tileAt 0 (B.w - B.f - B.h * (B.M - j) - B.P + i) j

private theorem dp : 0 < B.d := by
  rw [← B.spacing]
  exact mul_pos (by positivity) B.ap

private theorem dl : 0 ≤ B.d - 1 := B.gap.symm ▸ (mul_pos B.qp B.dp).le

private theorem start_bounds (i : ℕ) :
    B.start i * B.q ≤ i * B.d * B.z ∧ i * B.d * B.z < (B.start i + 1) * B.q := by
  have pos := B.dp
  have zp := B.zp
  have qp := B.qp
  exact ⟨(le_div_iff₀ qp).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ qp).mp (Nat.lt_floor_add_one _)⟩

private theorem shear {i j : ℕ} (lt : i * B.d * B.z < (j + 1) * B.q) :
    i * (B.d - 1) < (j + 1) * (B.p + B.h) := by
  apply lt_of_mul_lt_mul_right _ B.zp.le
  rw [B.gap, mul_assoc ((j : ℝ) + 1), B.slope]
  linarith only [mul_lt_mul_of_pos_right lt B.qp]

private theorem coords {i j : ℕ} {x : Point} (hx : x ∈ (B.tilted i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      x.1 - B.p * (B.M - x.2) = (i + u) * B.d ∧
      x.2 = B.start i + (j + v - B.start i + u * B.p) * B.a := by
  obtain ⟨u, v, hu, hu', hv, hv', cx, cy⟩ := inside_tile hx
  rw [B.cos, B.sin] at cx cy
  refine ⟨u, v, hu, hu', hv, hv',?_, by linarith⟩
  rw [cx, cy]
  linarith only [congrArg (fun y => u * y) B.spacing]

private theorem row {i j : ℕ} {x : Point} (hx : x ∈ (B.upright i j).openTile) :
    j < x.2 ∧ x.2 < j + 1 ∧
    i < x.1 - (B.w - B.f - B.h * (B.M - j) - B.P) ∧
    x.1 - (B.w - B.f - B.h * (B.M - j) - B.P) < i + 1 := by
  obtain ⟨u, v, hu, hu', hv, hv', cx, cy⟩ := inside_tile hx
  simp only [Real.cos_zero, Real.sin_zero] at cx cy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem base {i j : ℕ} {x : Point} (hj : B.start i ≤ j)
    (hx : x ∈ (B.tilted i j).openTile) : (B.start i : ℝ) < x.2 := by
  obtain ⟨u, v, hu,_, hv,_,_, eq⟩ := B.coords hx
  have jg : (B.start i : ℝ) ≤ j := by exact_mod_cast hj
  rw [eq]
  exact lt_add_of_pos_right _ (mul_pos (by linarith [mul_pos hu B.pp]) B.ap)

private theorem tilted_inside {i j : ℕ} {x : Point} (hi : i < B.P) (hj : j < B.M)
    (act : B.start i ≤ j) (hx : x ∈ (B.tilted i j).openTile) : x ∈ B.middle := by
  obtain ⟨u, v, hu, hu', hv, hv', cx, cy⟩ := B.coords hx
  have il : (i : ℝ) + 1 ≤ B.P := by exact_mod_cast hi
  have jl : (j : ℝ) + 1 ≤ B.M := by exact_mod_cast hj
  have y := B.base act hx
  have right : x.1 < B.w - B.f - B.h * (B.M - x.2) := by
    linarith only [B.width, cx, il, B.shear (B.start_bounds i).2,
      mul_lt_mul_of_pos_right hu' B.dp, mul_lt_mul_of_pos_left y (add_pos B.pp B.hp)]
  have top : x.2 < B.r + i * B.d * B.z := by
    have au : u * B.a ≤ 1 := by
      linarith only [mul_lt_mul_of_pos_right hu' B.ap, B.loss, B.qp]
    linarith only [cy, B.low, (B.start_bounds i).1,
      congrArg (fun t => (B.start i : ℝ) * t) B.loss,
      mul_le_mul_of_nonneg_right au B.pp.le,
      mul_lt_mul_of_pos_right (show j + v < (B.M : ℝ) by linarith) B.ap]
  have low : i * B.d < x.1 - B.p * (B.M - x.2) := by linarith [mul_pos hu B.dp]
  have below : x.2 < B.M := by
    by_contra! bad
    have le : (B.p + B.h) * B.z ≤ 1 := by
      rw [B.slope]
      nlinarith [B.loss, B.ap, B.qp]
    linarith only [top, B.high, mul_le_mul_of_nonneg_left le (sub_nonneg.mpr bad),
      mul_lt_mul_of_pos_right (show i * B.d < B.w + (B.p + B.h) * (x.2 - B.M)
        by linarith only [low, right, B.fnn]) B.zp]
  have left : i * B.d < x.1 := by linarith [mul_pos B.pp (sub_pos.mpr below)]
  have l := mul_nonneg (Nat.cast_nonneg i) B.dp.le
  exact ⟨⟨l.trans_lt left, by linarith [B.fnn, mul_pos B.hp (sub_pos.mpr below)],
    (Nat.cast_nonneg _).trans_lt y, by linarith [mul_lt_mul_of_pos_right left B.zp]⟩,
    by linarith, right⟩

private theorem flat {i j : ℕ} (idle : j < B.start i) :
    ((j : ℝ) + 1) * B.q ≤ i * B.d * B.z :=
  (mul_le_mul_of_nonneg_right (show (j : ℝ) + 1 ≤ B.start i by exact_mod_cast idle)
    B.qp.le).trans (B.start_bounds i).1

private theorem upright_inside {i j : ℕ} {x : Point} (hi : i < B.P) (hj : j < B.M)
    (idle : j < B.start i) (hx : x ∈ (B.upright i j).openTile) : x ∈ B.middle := by
  obtain ⟨y, y', u,_⟩ := B.row hx
  have il : (i : ℝ) + 1 ≤ B.P := by exact_mod_cast hi
  have jl : (j : ℝ) + 1 ≤ B.M := by exact_mod_cast hj
  have right : x.1 < B.w - B.f - B.h * (B.M - x.2) := by
    linarith only [il, (B.row hx).2.2.2, mul_lt_mul_of_pos_left y B.hp]
  have left : B.p * (B.M - j) + i + (j + 1 : ℝ) * (B.p + B.h) < x.1 := by
    linarith only [B.width, u, B.dl]
  have a := mul_nonneg (Nat.cast_nonneg j) (add_pos B.pp B.hp).le
  have b := mul_nonneg (sub_nonneg.mpr (show (j : ℝ) ≤ B.M by linarith)) B.pp.le
  have l : B.p * (B.M - j) < x.1 := by linarith [Nat.cast_nonneg (α := ℝ) i, B.pp, B.hp]
  have top : x.2 < B.r + B.z * x.1 := by
    have eq : B.a * B.d = 1 := by
      linarith only [B.gap, congrArg (fun t => t * B.d) B.loss]
    have step : (j + 1 : ℝ) * B.q * B.a ≤ i * B.z := by
      have a' := mul_le_mul_of_nonneg_right (B.flat idle) B.ap.le
      linarith only [a', congrArg (fun t => i * B.z * t) eq]
    linarith only [y', B.low, step, B.pp,
      mul_lt_mul_of_pos_right left B.zp, mul_nonneg b B.zp.le,
      mul_le_mul_of_nonneg_right jl B.ap.le,
      congrArg (fun t => (j + 1 : ℝ) * B.q * t) B.loss,
      congrArg (fun t => (j + 1 : ℝ) * t) B.slope,
      congrArg (fun t => (j + 1 : ℝ) * t) B.loss]
  exact ⟨⟨by linarith, by linarith [B.fnn, mul_pos B.hp (show 0 < B.M - x.2 by linarith)],
    (Nat.cast_nonneg j).trans_lt y, top⟩, by linarith [mul_lt_mul_of_pos_left y B.pp], right⟩

private theorem mixed {i j k l : ℕ} {x : Point}
    (act : B.start i ≤ j) (idle : l < B.start k)
    (hx : x ∈ (B.tilted i j).openTile) (hx' : x ∈ (B.upright k l).openTile) : False := by
  obtain ⟨u,_,_, hu,_,_, cx,_⟩ := B.coords hx
  obtain ⟨y, y', left,_⟩ := B.row hx'
  have ij : B.start i < l + 1 := by
    exact_mod_cast (show (B.start i : ℝ) < l + 1 from (B.base act hx).trans y')
  have sh := B.shear (B.start_bounds i).2
  have le : (B.start i : ℝ) ≤ l := by exact_mod_cast Nat.le_of_lt_succ ij
  have ik : i < k := by
    by_contra! h
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr h) B.dp.le) B.zp.le
    linarith only [B.flat idle, e, (B.start_bounds i).2, mul_le_mul_of_nonneg_right le B.qp.le]
  linarith only [cx, B.width, left, sh, show (i : ℝ) + 1 ≤ k by exact_mod_cast ik,
    mul_le_mul_of_nonneg_right le (add_pos B.pp B.hp).le,
    mul_lt_mul_of_pos_left y B.pp, mul_lt_mul_of_pos_right hu B.dp]

private theorem unique {i j : ℕ} {x : ℝ}
    (l : i < x) (u : x < i + 1) (l' : j < x) (u' : x < j + 1) : i = j :=
  index_eq (x := x-i) (y := x-j) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring)

/-- Each index contributes one tile. The switch from upright to tilted
is at the same height in a given column. -/
theorem main {A : Set ℝ} (zero : 0 ∈ A) (ang : B.α ∈ A) :
    Fits A B.middle (B.P * (B.M : ℝ)) := by
  let t (i : Fin B.P × Fin B.M) :=
    if B.start i.1 ≤ i.2 then B.tilted i.1 i.2 else B.upright i.1 i.2
  apply Fits.of_family t (by simp)
  · intro i
    unfold t
    split
    · exact ang
    · exact zero
  · intro i x
    unfold t
    split
    · exact B.tilted_inside i.1.isLt i.2.isLt (by assumption)
    · exact B.upright_inside i.1.isLt i.2.isLt (lt_of_not_ge (by assumption))
  · rintro ⟨i, j⟩ ⟨k, l⟩ x
    simp only [t]
    split <;> split <;> intro hx hx'
    · obtain ⟨u, v, hu, hu', hv, hv', cx, cy⟩ := B.coords hx
      obtain ⟨a, b, ha, ha', hb, hb', dx, dy⟩ := B.coords hx'
      have eq := mul_right_cancel₀ B.dp.ne' (cx.symm.trans dx)
      have e : i = k := Fin.ext (index_eq hu hu' ha ha' eq)
      subst k
      have ev := mul_right_cancel₀ B.ap.ne' (add_left_cancel (cy.symm.trans dy))
      have ua : u = a := by linarith
      rw [ua] at ev
      exact Prod.ext rfl (Fin.ext (index_eq hv hv' hb hb' (by linarith)))
    · exact (B.mixed (by assumption) (lt_of_not_ge (by assumption)) hx hx').elim
    · exact (B.mixed (by assumption) (lt_of_not_ge (by assumption)) hx' hx).elim
    · obtain ⟨y, y', u, u'⟩ := B.row hx
      obtain ⟨v, v', a, a'⟩ := B.row hx'
      have e : j = l := Fin.ext (unique y y' v v')
      subst l
      exact Prod.ext (Fin.ext (unique u u' a a')) rfl

end Block

end SquarePacking.WastedSpace.CompressionAngles.Explicit
