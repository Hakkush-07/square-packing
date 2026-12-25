module

public import SquarePacking.Finite.SevenDeletions.Projection
public import SquarePacking.Finite.SevenDeletions.Tilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Directional selectors for eight deletions

Each stored segment carries a selector at every parameter in [0,1].
A supplementary point uses a constant anchor and zero shift. We count all
eight images separately, including coincident ones on the symmetry axes.
-/

@[expose] public section

open MeasureTheory Set

namespace SquarePacking.Finite
namespace EightDeletions

open SevenDeletions.Projection

def target : ℕ := 997920000

/-- The coefficients follow the order in the integer row files. -/
structure Shift where
  a : ℤ
  b : ℤ
  f : ℤ
  g : ℤ
  c : ℤ
  d : ℤ

inductive Source where
  | segment (height index : ℕ) (shift : Shift)
  | point (x y : ℕ)

structure Entry where
  source : Source
  weight : ℕ

structure Witness (k : ℕ) where
  entries : Array Entry

variable {k n : ℕ}

def Witness.mass (w : Witness k) : ℕ :=
  8 * ∑ i : Fin w.entries.size, w.entries[i].weight

noncomputable section

def scale : ℝ := 20 * 2 ^ 26

/-- Linear interpolation between the axes and rays of slopes 1/8, 1 and 8.
The two upper quadrants can have different coefficients. -/
def quadrant (a f g : ℤ) (x y : ℝ) : ℝ :=
  (a * min x y + f * min (7 * y) (max (x - y) 0) + g * min (7 * x) (max (y - x) 0)) / scale

def Shift.upperHalf (s : Shift) (x y : ℝ) : ℝ :=
  if 0 ≤ x then quadrant s.a s.f s.g x y else quadrant s.b s.c s.d (-x) y

def Shift.value (s : Shift) (v : Point) : ℝ :=
  if 0 ≤ v.2 then s.upperHalf v.1 v.2 else -s.upperHalf (-v.1) (-v.2)

def Source.anchor (s : Source) (t : ℝ) : Point :=
  match s with
  | .segment h i _ => ((i + t) / 20, h / scale)
  | .point x y => (1 / 2 + x / 40, 1 / 2 + y / 40)

def Source.shift (s : Source) (v : Point) : ℝ :=
  match s with
  | .segment _ _ f => f.value v
  | .point _ _ => 0

abbrev Image := Bool × Bool × Bool

def swapAxes (b : Bool) (p : Point) := if b then (p.2, p.1) else p

def imagePoint (k : ℕ) (g : Image) (p : Point) : Point :=
  swapAxes g.1 (if g.2.1 then k - p.1 else p.1, if g.2.2 then k - p.2 else p.2)

/-- Apply the transpose of the linear part of the image map to the normal. -/
def pullNormal (g : Image) (v : Point) : Point :=
  let u := swapAxes g.1 v
  (if g.2.1 then -u.1 else u.1, if g.2.2 then -u.2 else u.2)

def Source.value (s : Source) (k : ℕ) (g : Image) (t : ℝ) (v : Point) : ℝ :=
  coord v (imagePoint k g (s.anchor t)) + s.shift (pullNormal g v)

def Source.claim (s : Source) (k : ℕ) (g : Image) (q : UnitSquare) : Set ℝ :=
  Icc 0 1 ∩ {t | ∀ v, s.value k g t v ∈ Icc (lower q v) (upper q v)}

/-- The farthest coordinate in a cell of width two is one unit beyond the
distance to its midpoint. Coordinates here are fortieths from (1/2,1/2). -/
private theorem cell_axis {x u i : ℝ}
    (h : 40 * (x - 1 / 2) ∈ Icc (2 * i) (2 * i + 2)) :
    (40 * (1 / 2 + u / 40 - x)) ^ 2 ≤ (1 + |2 * i + 1 - u|) ^ 2 := by
  have bd : |40 * (1 / 2 + u / 40 - x)| ≤ 1 + |2 * i + 1 - u| := by
    apply abs_le.mpr
    constructor <;> linarith [h.1, h.2, le_abs_self (2 * i + 1 - u), neg_le_abs (2 * i + 1 - u)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bd 2

/-- A credited point has a full selector claim for every angle in the
center cell. The indices u,v describe this particular reflected image. -/
theorem point_claim {q : UnitSquare} {x y : ℕ} {g : Image} {i j u v : ℝ}
    (image : imagePoint k g (1 / 2 + x / 40, 1 / 2 + y / 40) = (1 / 2 + u / 40, 1 / 2 + v / 40))
    (hx : 40 * (q.center.1 - 1 / 2) ∈ Icc (2 * i) (2 * i + 2))
    (hy : 40 * (q.center.2 - 1 / 2) ∈ Icc (2 * j) (2 * j + 2))
    (test : (1 + |2 * i + 1 - u|) ^ 2 + (1 + |2 * j + 1 - v|) ^ 2 ≤ 400) :
    (Source.point x y).claim k g q = Icc 0 1 := by
  let p : Point := (1 / 2 + u / 40, 1 / 2 + v / 40)
  have disk : (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 ≤ 1 / 4 := by
    dsimp [p]
    linarith [cell_axis (u := u) hx, cell_axis (u := v) hy]
  have rot : (q.coord p).1 ^ 2 + (q.coord p).2 ^ 2 =
      (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 := by
    unfold UnitSquare.coord
    linear_combination ((p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2) *
      Real.sin_sq_add_cos_sq q.angle
  have inside : p ∈ q.closedTile := by
    have half (a : ℝ) (ha : a ^ 2 ≤ 1 / 4) : a ∈ Icc (-(1 / 2)) (1 / 2) := by
      constructor <;> nlinarith
    exact ⟨half _ (by linarith [sq_nonneg (q.coord p).2]),
      half _ (by linarith [sq_nonneg (q.coord p).1])⟩
  refine Subset.antisymm inter_subset_left fun t ht => ⟨ht, fun n => ?_⟩
  simp only [Source.value, Source.anchor, image, Source.shift, add_zero]
  exact SevenDeletions.Projection.mem inside n

private theorem Source.measurable (s : Source) (k : ℕ) (g : Image) (q : UnitSquare) :
    MeasurableSet (s.claim k g q) := by
  apply MeasurableSet.inter measurableSet_Icc
  simp only [ofPred_forall]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro v
  have hc : Continuous (fun t => s.value k g t v) := by
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> cases s <;>
      simp only [value, anchor, coord, imagePoint, swapAxes, Bool.false_eq_true, ↓reduceIte] <;>
      fun_prop
  exact isClosed_Icc.preimage hc

private theorem Source.matches {s : Source} {g : Image} {q : UnitSquare} {t : ℝ}
    (h : t ∈ s.claim k g q) : Selector.matchesProjections (s.value k g t) q := by
  intro v
  obtain ⟨p, hp, hl⟩ := (endpoints q v).1.1
  obtain ⟨r, hr, hu⟩ := (endpoints q v).2.1
  exact ⟨⟨p, hp, hl.le.trans (h.2 v).1⟩, r, hr, (h.2 v).2.trans hu.ge⟩

def Witness.score (w : Witness k) (q : UnitSquare) : ℝ :=
  ∑ i : Fin w.entries.size, (w.entries[i].weight : ℝ) *
    ∑ g : Image, volume.real (w.entries[i].source.claim k g q)

/-- The continuous geometric check supplied by the external subdivision. -/
def Witness.Covers (w : Witness k) : Prop :=
  ∀ q : UnitSquare, q.closedTile ⊆ rect k k → SevenDeletions.Tilted q →
    (target : ℝ) ≤ w.score q

/-- Integrate disjoint projection claims over the unit parameter interval. -/
theorem Witness.sum_le (w : Witness k) {tile : Fin n → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ j, w.score (tile j) ≤ w.mass := by
  have one (s : Source) (g : Image) :
      ∑ j, volume.real (s.claim k g (tile j)) ≤ 1 := by
    have fin : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
    have pair : Pairwise fun j l => Disjoint (s.claim k g (tile j)) (s.claim k g (tile l)) :=
      fun _ _ h => disjoint_left.mpr fun _ hj hl =>
        Selector.intersects_of_projections (Source.matches hj) (Source.matches hl) (hd h)
    rw [← measureReal_iUnion_fintype pair (fun _ => s.measurable _ _ _)
      (fun _ => measure_ne_top_of_subset inter_subset_left fin)]
    exact (measureReal_mono (iUnion_subset fun _ => inter_subset_left) fin).trans_eq
      (by simp [Real.volume_real_Icc])
  unfold score mass
  rw [Finset.sum_comm, Nat.cast_mul, Nat.cast_sum, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum fun g _ => one w.entries[i].source g).trans_eq
    (by norm_num [Image, Fintype.card_prod])

end

theorem Witness.exact_side {w : Witness k} (cover : w.Covers)
    (cost : w.mass < n * target) (hn : n ≤ k ^ 2) : minimumSide n = k := by
  refine le_antisymm ((minimumSide_mono hn).trans_eq (minimumSide_sq k)) ?_
  by_contra! h
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained n
  obtain ⟨tile, inside, tilt, hd⟩ := SevenDeletions.exists_tilted P hx h
  have bad : (n : ℝ) * target ≤ w.mass := calc
    _ = ∑ _ : Fin n, (target : ℝ) := by simp
    _ ≤ ∑ i, w.score (tile i) := Finset.sum_le_sum fun i _ => cover _ (inside i) (tilt i)
    _ ≤ _ := w.sum_le hd
  exact cost.not_ge (by exact_mod_cast bad)

end EightDeletions

open EightDeletions

theorem minimumSide_281 {w : Witness 17} (mass : w.mass = 280378745800)
    (cover : w.Covers) : minimumSide 281 = 17 := by
  simpa using Witness.exact_side (n := 281) cover (by rw [mass]; decide) (by decide)

theorem minimumSide_281_interval {w : Witness 17} (mass : w.mass = 280378745800)
    (cover : w.Covers) {n : ℕ} (lo : 281 ≤ n) (hi : n ≤ 289) : minimumSide n = 17 := by
  refine le_antisymm ?_ ((minimumSide_281 mass cover).symm.trans_le (minimumSide_mono lo))
  simpa using (minimumSide_mono (show n ≤ 17 ^ 2 by omega)).trans_eq (minimumSide_sq 17)

theorem minimumSide_316 {w : Witness 18} (mass : w.mass = 315326047760)
    (cover : w.Covers) : minimumSide 316 = 18 := by
  simpa using Witness.exact_side (n := 316) cover (by rw [mass]; decide) (by decide)

theorem minimumSide_316_interval {w : Witness 18} (mass : w.mass = 315326047760)
    (cover : w.Covers) {n : ℕ} (lo : 316 ≤ n) (hi : n ≤ 324) : minimumSide n = 18 := by
  refine le_antisymm ?_ ((minimumSide_316 mass cover).symm.trans_le (minimumSide_mono lo))
  simpa using (minimumSide_mono (show n ≤ 18 ^ 2 by omega)).trans_eq (minimumSide_sq 18)

end SquarePacking.Finite
