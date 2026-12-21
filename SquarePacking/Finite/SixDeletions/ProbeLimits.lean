module

public import SquarePacking.Finite.SixDeletions.Obstruction
public import SquarePacking.Finite.SixDeletions.GridMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine probes on a frozen corner grid

For the coordinate normal to a segment the decision is one-sided. For
the tangential coordinate we can take the limit in the clipped length.
Only comparisons at 0 and at a single positive gap are needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

open Filter Layout
open scoped Topology NNReal

namespace ProbeRow

structure Motion where
  base : ℝ
  speed : ℝ

def Motion.atGap (x : Motion) (e : ℝ) := x.base + x.speed * e

def Motion.bounded (x : Motion) (k e : ℝ) : Prop :=
  x.atGap e ∈ Icc 0 (k - 1)

def Motion.hit (x : Motion) (p : ℕ) (e : ℝ) : Prop :=
  (p : ℝ) / 10 ∈ Icc (x.atGap e) (x.atGap e + 1)

/-- No line enters or leaves after the initial instant. -/
def Motion.stable (x : Motion) (p : ℕ) (d : ℝ) : Prop :=
  (x.hit p 0 ∧ x.hit p d) ∨
  ((p : ℝ) / 10 ≤ x.atGap 0 ∧ (p : ℝ) / 10 < x.atGap d) ∨
  (x.atGap 0 + 1 ≤ (p : ℝ) / 10 ∧ x.atGap d + 1 < (p : ℝ) / 10)

private theorem between {a b e d : ℝ} (he : e ∈ Ioc 0 d)
    (h : 0 ≤ a) (h' : 0 ≤ a + b * d) : 0 ≤ a + b * e := by
  rcases le_total 0 b with hb | hb
  · exact add_nonneg h (mul_nonneg hb he.1.le)
  · linarith [mul_le_mul_of_nonpos_left he.2 hb]

private theorem strict {a b e d : ℝ} (he : e ∈ Ioc 0 d)
    (h : 0 ≤ a) (h' : 0 < a + b * d) : 0 < a + b * e := by
  rcases lt_or_ge 0 b with hb | hb
  · exact add_pos_of_nonneg_of_pos h (mul_pos hb he.1)
  · linarith [mul_le_mul_of_nonpos_left he.2 hb]

private theorem bounds {x : Motion} {k e d : ℝ} (he : e ∈ Ioc 0 d)
    (h : x.bounded k 0) (h' : x.bounded k d) : x.bounded k e := by
  simp only [Motion.bounded, Motion.atGap, mem_Icc, mul_zero, add_zero] at *
  exact ⟨between he h.1 h'.1, by
    linarith [between (a := k - 1 - x.base) (b := -x.speed) he (by linarith [h.2])
      (by linarith [h'.2])]⟩

private theorem hits {x : Motion} {p : ℕ} {e d : ℝ} (he : e ∈ Ioc 0 d)
    (h : x.stable p d) : x.hit p e ↔ x.hit p d := by
  simp only [Motion.stable, Motion.hit, Motion.atGap, mem_Icc, mul_zero, add_zero] at *
  rcases h with ⟨h, h'⟩ | ⟨l, l'⟩ | ⟨u, u'⟩
  · refine iff_of_true ⟨?_, ?_⟩ h'
    · linarith [between (a := p / 10 - x.base) (b := -x.speed) he (by linarith [h.1])
        (by linarith [h'.1])]
    · linarith [between (a := x.base + 1 - p / 10) (b := x.speed) he (by linarith [h.2])
        (by linarith [h'.2])]
  · have := strict (a := x.base - p / 10) (b := x.speed) he (by linarith) (by linarith)
    exact iff_of_false (fun h => by linarith [h.1]) (fun h => by linarith [h.1])
  · have := strict (a := p / 10 - x.base - 1) (b := -x.speed) he (by linarith) (by linarith)
    exact iff_of_false (fun h => by linarith [h.2]) (fun h => by linarith [h.2])

def Motion.before (x y : Motion) (d : ℝ) : Prop :=
  x.atGap 0 + 1 ≤ y.atGap 0 ∧ x.atGap d + 1 < y.atGap d

private theorem separated {x y : Motion} {e d : ℝ} (he : e ∈ Ioc 0 d)
    (h : x.before y d) : x.atGap e + 1 < y.atGap e := by
  simp only [Motion.before, Motion.atGap, mul_zero, add_zero] at *
  linarith [strict (a := y.base - x.base - 1) (b := y.speed - x.speed) he
    (by linarith [h.1]) (by linarith [h.2])]

def box (x y : Motion) (e : ℝ) : Set Point :=
  Icc (x.atGap e) (x.atGap e + 1) ×ˢ Icc (y.atGap e) (y.atGap e + 1)

def tile (x y : Motion) (e : ℝ) : UnitSquare :=
  ⟨(x.atGap e + 1/2, y.atGap e + 1/2), 0⟩

theorem tile_eq (x y : Motion) (e : ℝ) : (tile x y e).closedTile = box x y e := by
  ext p
  simp only [tile, UnitSquare.closedTile, UnitSquare.coord, mem_preimage, mem_prod,
    Real.sin_zero, Real.cos_zero, mul_one, mul_zero, add_zero, zero_add, box, mem_Icc]
  constructor <;> rintro ⟨⟨h, k⟩, l, m⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

def overlap (x : Motion) (j : ℕ) (e : ℝ) : ℝ :=
  max (min 1 (10 * (x.atGap e + 1) - j) - max 0 (10 * x.atGap e - j)) 0

open scoped Classical in
def limitEntry (x y : Motion) (p j : ℕ) (d : ℝ) :=
  if y.hit p d then overlap x j 0 else 0

private theorem entry_limit {x y : Motion} {p j : ℕ} {d : ℝ} (hd : 0 < d)
    (h : y.stable p d) : Tendsto (fun e => fraction (box x y e) p j)
      (𝓝[>] 0) (𝓝 (limitEntry x y p j d)) := by
  classical
  unfold limitEntry
  have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioc 0 d := Ioc_mem_nhdsGT hd
  split
  next hy =>
    have cont : Continuous (overlap x j) := by unfold overlap Motion.atGap; fun_prop
    refine (cont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.congr' (ev.mono ?_)
    intro e he
    have hit := (hits he h).mpr hy
    have eq : part (box x y e) p j =
        Icc (max 0 (10 * x.atGap e - j)) (min 1 (10 * (x.atGap e + 1) - j)) := by
      ext t
      simp only [part, point, mem_inter_iff, mem_preimage, box, mem_prod, mem_Icc,
        max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c, f⟩, _⟩
        exact ⟨⟨a, by linarith⟩, b, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, f⟩
        exact ⟨⟨a, c⟩, ⟨by linarith, by linarith⟩, hit⟩
    change overlap x j e = volume.real (part (box x y e) p j)
    rw [eq, Real.volume_real_Icc]
    rfl
  next hy =>
    refine tendsto_const_nhds.congr' (ev.mono ?_)
    intro e he
    have eq : part (box x y e) p j = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ht => hy ((hits he h).mp ht.2.2)
    simp [fraction, eq]

variable (r : ProbeRow)

def frozen (C : Grid) (p j : ℕ) : ℕ :=
  let y := edge (10 * r.side + 1) p
  let x := edge (10 * r.side) j
  if y ≤ r.depthTenths ∧ x < r.depthTenths then C y x else 0

def field (C : Grid) := layer (10 * r.side + 1) (10 * r.side) (r.frozen C)

def prescribedField (C : Grid) : Measure Point :=
  (scale : ℝ≥0)⁻¹ • cross (r.field C) (r.field C)

instance (C : Grid) : IsFiniteMeasure (r.field C) := by unfold field; infer_instance

instance (C : Grid) : IsFiniteMeasure (r.prescribedField C) := by
  unfold prescribedField
  infer_instance

def limitSum (C : Grid) (x y : Motion) (d : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (10 * r.side + 1), ∑ j ∈ Finset.range (10 * r.side),
    (r.frozen C p j : ℝ) * limitEntry x y p j d

abbrev Index := Fin (4 * r.arm.length + if Even r.side then 1 else 0)

def Good (x : Motion) (d : ℝ) : Prop :=
  x.bounded r.side 0 ∧ x.bounded r.side d ∧
    ∀ p < 10 * r.side + 1, x.stable p d

/-- The exact finite tests in obstruction.py, including all rotated arms. -/
structure Checks (C : Grid) (X Y : r.Index → Motion) (d : ℝ) : Prop where
  pos : 0 < d
  cost : 2 * size (10 * r.side + 1) (10 * r.side) (r.frozen C) = r.prescribed
  good : ∀ i, r.Good (X i) d ∧ r.Good (Y i) d
  apart : Pairwise fun i j => (X i).before (X j) d ∨ (X j).before (X i) d ∨
    (Y i).before (Y j) d ∨ (Y j).before (Y i) d
  total : ∑ i, ((scale : ℝ) - (r.limitSum C (X i) (Y i) d +
    r.limitSum C (Y i) (X i) d)) = r.deficit

variable {r} {C : Grid} {d : ℝ}

private theorem field_limit {x y : Motion} (hd : 0 < d) (hy : r.Good y d) :
    Tendsto (fun e => (r.field C).real (box x y e)) (𝓝[>] 0) (𝓝 (r.limitSum C x y d)) := by
  have hm (e) : MeasurableSet (box x y e) := measurableSet_Icc.prod measurableSet_Icc
  simp only [field, layer_real _ _ _ (hm _), score, limitSum]
  exact tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun j _ =>
    (entry_limit hd (hy.2.2 p (Finset.mem_range.mp hp))).const_mul _

theorem Checks.test {X Y : r.Index → Motion} (c : r.Checks C X Y d) :
    r.Test (r.prescribedField C) := by
  have value (S : Set Point) (hs : MeasurableSet S) :
      (r.prescribedField C).real S = ((r.field C).real S + (r.field C).real (flip S)) / scale := by
    rw [prescribedField, measureReal_nnreal_smul_apply, cross_real _ _ hs,
      NNReal.coe_inv, NNReal.coe_natCast, div_eq_inv_mul]
  refine ⟨?_, fun e i => tile (X i) (Y i) e, ?_, ?_⟩
  · have hm : MeasurableSet (rect r.side r.side) := measurableSet_Icc.prod measurableSet_Icc
    have eq : flip (rect r.side r.side) = rect r.side r.side := Set.ext fun _ => and_comm
    rw [value _ hm, eq, ← two_mul, ← c.cost, Nat.cast_mul, Nat.cast_ofNat,
      field, layer_real _ _ _ hm]
    congr 2
    simp only [score, size, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j hj => ?_
    rw [fraction_board (Finset.mem_range.mp hp) (Finset.mem_range.mp hj), mul_one]
  · filter_upwards [Ioc_mem_nhdsGT c.pos] with e he
    constructor
    · intro i
      rw [tile_eq]
      have sub {x : Motion} (hx : r.Good x d) :
          Icc (x.atGap e) (x.atGap e + 1) ⊆ Icc 0 (r.side : ℝ) :=
        Icc_subset_Icc (bounds he hx.1 hx.2.1).1
          (by linarith [(bounds he hx.1 hx.2.1).2])
      exact Set.prod_mono (sub (c.good i).1) (sub (c.good i).2)
    · intro i j hij
      rw [tile_eq, tile_eq]
      apply disjoint_left.mpr
      rintro p ⟨⟨a, b⟩, l, u⟩ ⟨⟨a', b'⟩, l', u'⟩
      rcases c.apart hij with h | h | h | h <;> linarith [separated he h]
  · rw [← c.total, Finset.sum_div]
    refine tendsto_finsetSum _ fun i _ => ?_
    have f (e) : flip (box (X i) (Y i) e) = box (Y i) (X i) e := Set.ext fun _ => and_comm
    have hm (e) : MeasurableSet (box (X i) (Y i) e) := measurableSet_Icc.prod measurableSet_Icc
    have h := (field_limit (C := C) (x := X i) c.pos (c.good i).2).add
      (field_limit (C := C) (x := Y i) c.pos (c.good i).1)
    simp only [tile_eq, value _ (hm _), f, sub_div, div_self (by norm_num [scale] :
      (scale : ℝ) ≠ 0)]
    exact tendsto_const_nhds.sub (h.div_const _)

end ProbeRow

end SquarePacking.Finite.SixDeletions
