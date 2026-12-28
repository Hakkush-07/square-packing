module

public import SquarePacking.Covering.Rectangles
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Four corner grids for a real rectangle

Approach one upright cell at a time by translations into the board.
The resulting half-open cells partition each corner grid exactly.
The closed overlap intervals may be singletons.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace SquarePacking.Covering

namespace Cut

def interval (right : Bool) (x w : ℝ) :=
  if right then Ioc x (x + w) else Ico x (x + w)

def Fits (right : Bool) (a b x w : ℝ) : Prop :=
  if right then a ≤ x ∧ x + w < b else a < x ∧ x + w ≤ b

private def shift (right : Bool) (x δ : ℝ) := if right then x + δ else x - δ

private theorem interval_meas (right : Bool) (x w : ℝ) : MeasurableSet (interval right x w) := by
  cases right <;> simp [interval, measurableSet_Ioc, measurableSet_Ico]

private theorem approach (right : Bool) (x t : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), t ∈ Icc (shift right x δ) (shift right x δ + 1) ↔
      t ∈ interval right x 1 := by
  have h (u : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (t ≤ u + δ ↔ t ≤ u) ∧ (u + δ ≤ t ↔ u < t) ∧
      (t ≤ u - δ ↔ t < u) ∧ (u - δ ≤ t ↔ u ≤ t) := by
    rcases lt_trichotomy t u with l | l | l
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr l)] with δ hδ
      obtain ⟨_, _⟩ := hδ
      grind
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      change 0 < δ at hδ
      grind
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr l)] with δ hδ
      obtain ⟨_, _⟩ := hδ
      grind
  filter_upwards [h x, h (x + 1)] with δ h₁ h₂
  cases right <;> simp only [shift, interval, Bool.false_eq_true, ite_false, ite_true, mem_Icc,
    mem_Ioc, mem_Ico] <;> grind

private theorem fits_shift {d : Bool} {a b x : ℝ} (fit : Fits d a b x 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Icc (shift d x δ) (shift d x δ + 1) ⊆ Ioo a b := by
  cases d
  · change a < x ∧ x + 1 ≤ b at fit
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr fit.1)] with δ hδ
    simp only [shift, Bool.false_eq_true, ite_false]
    rintro z ⟨_, _⟩
    constructor <;> linarith [hδ.1, hδ.2]
  · change a ≤ x ∧ x + 1 < b at fit
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr fit.2)] with δ hδ
    simp only [shift, ite_true]
    rintro z ⟨_, _⟩
    constructor <;> linarith [hδ.1, hδ.2]

variable {a b c d x y : ℝ} {Θ : Set Real.Angle} {μ : Measure Point}
  [IsFiniteMeasure μ] {h v : Bool}

private theorem cell (cov : TestsOn (box a b c d) Θ μ) (up : 0 ∈ Θ)
    (hx : Fits h a b x 1) (hy : Fits v c d y 1) :
    1 ≤ μ.real (interval h x 1 ×ˢ interval v y 1) := by
  let Q (δ : ℝ) : UnitSquare := ⟨(shift h x δ + 1 / 2, shift v y δ + 1 / 2), 0⟩
  have tiles (δ : ℝ) : (Q δ).closedTile =
      Icc (shift h x δ) (shift h x δ + 1) ×ˢ Icc (shift v y δ) (shift v y δ + 1) := by
    ext p
    simp only [Q, UnitSquare.closedTile, mem_preimage, mem_prod, UnitSquare.coord,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, mem_Icc]
    grind
  have lim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
    (As := fun δ => (Q δ).closedTile) (A := interval h x 1 ×ˢ interval v y 1)
    (𝓝[>] (0 : ℝ)) μ (fun δ => (Q δ).isClosed_closedTile.measurableSet) (by
      intro p
      filter_upwards [approach h x p.1, approach v y p.2] with δ left top
      rw [tiles, mem_prod, mem_prod]
      exact and_congr left top)
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp lim)
  filter_upwards [fits_shift hx, fits_shift hy] with δ l r
  refine cov (Q δ) ?_ (by simpa [Q, orientation] using up)
  rw [tiles]
  exact fun p hp => ⟨l hp.1, r hp.2⟩

private theorem break_interval (h : Bool) (x : ℝ) (i : ℕ) :
    interval h x (↑(i + 1 : ℕ)) = interval h x i ∪ interval h (x + i) 1 ∧
      Disjoint (interval h x i) (interval h (x + i) 1) := by
  have le : x ≤ x + i := by simp
  have lt : x + i ≤ x + i + 1 := by linarith
  rw [Nat.cast_add_one]
  cases h
  · exact ⟨by simp [interval, ← add_assoc, Ico_union_Ico_eq_Ico le lt],
      disjoint_left.mpr fun _ l r => l.2.not_ge r.1⟩
  · exact ⟨by simp [interval, ← add_assoc, Ioc_union_Ioc_eq_Ioc le lt],
      disjoint_left.mpr fun _ l r => r.1.not_ge l.2⟩

private theorem smaller {n : ℕ} (fit : Fits h a b x ↑(n + 1 : ℕ)) :
    Fits h a b x n ∧ Fits h a b (x + n) 1 := by
  have nn := Nat.cast_nonneg (α := ℝ) n
  rw [Nat.cast_add_one] at fit
  cases h <;> simp [Fits] at * <;> grind

theorem corner (cov : TestsOn (box a b c d) Θ μ) (up : 0 ∈ Θ)
    {n m : ℕ} (hx : Fits h a b x n) (hy : Fits v c d y m) :
    (n : ℝ) * m ≤ μ.real (interval h x n ×ˢ interval v y m) := by
  have col (t : ℝ) (ht : Fits h a b t 1) :
      (m : ℝ) ≤ μ.real (interval h t 1 ×ˢ interval v y m) := by
    induction m with
    | zero => rw [Nat.cast_zero]; exact measureReal_nonneg
    | succ m ih =>
      obtain ⟨eq, dis⟩ := break_interval v y m
      obtain ⟨lo, hi⟩ := smaller hy
      rw [eq, prod_union, measureReal_union (μ := μ)
        (s₁ := interval h t 1 ×ˢ interval v y m)
        (s₂ := interval h t 1 ×ˢ interval v (y + m) 1)
        (disjoint_left.mpr fun _ l r => disjoint_left.mp dis l.2 r.2)
        ((interval_meas ..).prod (interval_meas ..)), Nat.cast_add_one]
      exact add_le_add (ih lo) (cell cov up ht hi)
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact measureReal_nonneg
  | succ n ih =>
    obtain ⟨eq, dis⟩ := break_interval h x n
    obtain ⟨lo, hi⟩ := smaller hx
    rw [eq, union_prod, measureReal_union (μ := μ)
      (s₁ := interval h x n ×ˢ interval v y m)
      (s₂ := interval h (x + n) 1 ×ˢ interval v y m)
      (disjoint_left.mpr fun _ l r => disjoint_left.mp dis l.1 r.1)
      ((interval_meas ..).prod (interval_meas ..)),
      Nat.cast_add_one, add_mul, one_mul]
    exact add_le_add (ih lo) (col _ hi)

/-- Integer lengths at opposite ends. For ceiling cuts the overlap width
is the difference between the ceiling and the side length. -/
structure Split (a b : ℝ) (n m : ℕ) : Prop where
  left : a + n < b
  right : a < b - m
  overlap : b - m ≤ a + n

variable {n m i j : ℕ}

private theorem sets (h : Split a b n m) :
    interval true a n ∪ interval false (b - m) m = Ioo a b ∧
    interval true a n ∩ interval false (b - m) m = Icc (b - m) (a + n) := by
  obtain ⟨l, r, o⟩ := h
  constructor <;> ext t <;> simp only [interval, ite_true, Bool.false_eq_true, ite_false,
    mem_union, mem_inter_iff, mem_Ioo, mem_Ioc, mem_Ico, mem_Icc] <;> grind

private theorem split_first (h : Split a b n m) {S : Set ℝ} (ms : MeasurableSet S) :
    μ.real (interval true a n ×ˢ S) + μ.real (interval false (b - m) m ×ˢ S) =
    μ.real (Ioo a b ×ˢ S) + μ.real (Icc (b - m) (a + n) ×ˢ S) := by
  rw [← measureReal_union_add_inter ((interval_meas ..).prod ms),
    ← union_prod, ← inter_prod, (sets h).1, (sets h).2]

private theorem split_second (h : Split c d i j) {S : Set ℝ} (ms : MeasurableSet S) :
    μ.real (S ×ˢ interval true c i) + μ.real (S ×ˢ interval false (d - j) j) =
    μ.real (S ×ˢ Ioo c d) + μ.real (S ×ˢ Icc (d - j) (c + i)) := by
  rw [← measureReal_union_add_inter (ms.prod (interval_meas ..)),
    ← prod_union, ← prod_inter, (sets h).1, (sets h).2]

/-- Both overlap strips and their intersection must be counted, including
the case of two lines intersecting at a point of positive mass. -/
theorem four_corners (cov : TestsOn (box a b c d) Θ μ) (up : 0 ∈ Θ)
    (horizontal : Split a b n m) (vertical : Split c d i j) :
    ((n : ℝ) + m) * (i + (j : ℝ)) ≤ μ.real (box a b c d) +
      μ.real (Icc (b - m) (a + n) ×ˢ Ioo c d) +
      μ.real (Ioo a b ×ˢ Icc (d - j) (c + i)) +
      μ.real (Icc (b - m) (a + n) ×ˢ Icc (d - j) (c + i)) := by
  have l : Fits true a b a n := ⟨le_rfl, horizontal.left⟩
  have r : Fits false a b (b - m) m := ⟨horizontal.right, by linarith⟩
  have u : Fits true c d c i := ⟨le_rfl, vertical.left⟩
  have v : Fits false c d (d - j) j := ⟨vertical.right, by linarith⟩
  have lower := add_le_add (add_le_add (corner cov up l u) (corner cov up r u))
    (add_le_add (corner cov up l v) (corner cov up r v))
  rw [split_first horizontal (interval_meas ..), split_first horizontal (interval_meas ..),
    add_add_add_comm (μ.real _) (μ.real _) (μ.real _) (μ.real _),
    split_second vertical measurableSet_Ioo, split_second vertical measurableSet_Icc] at lower
  unfold box
  linarith only [lower]

end Cut

end SquarePacking.Covering
