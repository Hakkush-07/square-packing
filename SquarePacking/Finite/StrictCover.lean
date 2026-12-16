module

public import SquarePacking.Deficiency.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp

/-! # Counting closed tiles after a strict enlargement

A charge on a line or a point may be counted twice on touching tiles.
When both sides can grow strictly, dilating the centres makes even the
closed tiles disjoint. This also permits charges on intersecting families.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking

private def dilateCenter (s : ℝ) (q : UnitSquare) : UnitSquare :=
  {q with center := (s * q.center.1, s * q.center.2)}

private theorem pull_dilateCenter {s : ℝ} (hs : 1 < s) {q : UnitSquare} {p : Point}
    (hp : p ∈ (dilateCenter s q).closedTile) : (p.1 / s, p.2 / s) ∈ q.openTile := by
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have he : q.coord (p.1 / s, p.2 / s) =
      (((dilateCenter s q).coord p).1 / s, ((dilateCenter s q).coord p).2 / s) := by
    ext <;> simp only [UnitSquare.coord, dilateCenter] <;> field_simp
  have shrink {u : ℝ} (h : u ∈ Icc (-(1 / 2)) (1 / 2)) :
      u / s ∈ Ioo (-(1 / 2)) (1 / 2) :=
    ⟨(lt_div_iff₀ hs₀).mpr (by linarith [h.1]), (div_lt_iff₀ hs₀).mpr (by linarith [h.2])⟩
  rw [UnitSquare.openTile, mem_preimage, he]
  exact ⟨shrink hp.1, shrink hp.2⟩

/-- The same factor works in both directions, including on nonsquare boards. -/
theorem Packing.exists_closed_disjoint {ι : Type*} {x y a b : ℝ} (P : Packing ι x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x < a) (hb : y < b) :
    ∃ tile : ι → UnitSquare, (∀ i, (tile i).closedTile ⊆ rect a b) ∧
      Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile := by
  let s := min ((a + 1) / (x + 1)) ((b + 1) / (y + 1))
  have hs : 1 < s := lt_min ((one_lt_div (by linarith : 0 < x + 1)).mpr (by linarith))
    ((one_lt_div (by linarith : 0 < y + 1)).mpr (by linarith))
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have grow {u z c : ℝ} (hu : 0 ≤ u) (hr : s ≤ (c + 1) / (u + 1))
      (hz : z / s ∈ Ioo 0 u) : z ∈ Icc 0 c := by
    have ht := (le_div_iff₀ (show 0 < u + 1 by linarith)).mp hr
    exact ⟨by linarith [(lt_div_iff₀ hs₀).mp hz.1],
      by linarith [(div_lt_iff₀ hs₀).mp hz.2]⟩
  refine ⟨fun i => dilateCenter s (P.tile i), ?_, ?_⟩
  · intro i p hp
    have h := P.openTile_subset i (pull_dilateCenter hs hp)
    exact ⟨grow hx (min_le_left ..) h.1, grow hy (min_le_right ..) h.2⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (P.disjoint hij)
      (pull_dilateCenter hs hi) (pull_dilateCenter hs hj)

namespace Finite

/-- A selector can credit at most one member of a closed-disjoint family. -/
structure Selector where
  accepts : UnitSquare → Prop
  intersects : ∀ q r, accepts q → accepts r → ¬Disjoint q.closedTile r.closedTile
  weight : ℝ
  nonneg : 0 ≤ weight

/-- The selector value lies between the two extremes of every linear projection. -/
def Selector.matchesProjections (value : Point → ℝ) (q : UnitSquare) : Prop :=
  ∀ v : Point, (∃ p ∈ q.closedTile, p.1 * v.1 + p.2 * v.2 ≤ value v) ∧
    ∃ p ∈ q.closedTile, value v ≤ p.1 * v.1 + p.2 * v.2

/-- A separating direction would place the same value in two disjoint intervals.
This works for arbitrary values, including the piecewise linear data at sides 9 and 10. -/
theorem Selector.intersects_of_projections {value : Point → ℝ} {q r : UnitSquare}
    (hq : matchesProjections value q) (hr : matchesProjections value r) :
    ¬Disjoint q.closedTile r.closedTile := by
  intro hd
  obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed
    q.convex_closedTile q.isCompact_closedTile r.convex_closedTile
    r.isCompact_closedTile.isClosed hd
  let v : Point := (f (1, 0), f (0, 1))
  have eval (p : Point) : f p = p.1 * v.1 + p.2 * v.2 := by
    have he : p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) = p := by ext <;> simp
    exact (congrArg f he.symm).trans (by rw [map_add, map_smul, map_smul]; rfl)
  obtain ⟨x, hx, hxv⟩ := (hq v).2
  obtain ⟨y, hy, hyv⟩ := (hr v).1
  have hxy := ((ha x hx).trans hab).trans (hb y hy)
  rw [eval x, eval y] at hxy
  exact hxy.not_ge (hyv.trans hxv)

def Selector.directional (value : Point → ℝ) {w : ℝ} (hw : 0 ≤ w) : Selector where
  accepts := matchesProjections value
  intersects _ _ := intersects_of_projections
  weight := w
  nonneg := hw

open scoped Classical in
def Selector.charge (S : Selector) (q : UnitSquare) : ℝ := if S.accepts q then S.weight else 0

theorem Selector.sum_le {n : ℕ} (S : Selector) (tile : Fin n → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ i, S.charge (tile i) ≤ S.weight := by
  classical
  by_cases h : ∃ i, S.accepts (tile i)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [charge, hi]
    · intro j _ hji
      have hj : ¬ S.accepts (tile j) := fun hj => S.intersects _ _ hj hi (hd hji)
      simp [charge, hj]
  · push Not at h
    simpa [charge, h] using S.nonneg

/-- A covering measure may be singular. The threshold and all charges
are in the same units. A pure measure uses zero selectors. -/
structure StrictCover (a b threshold : ℝ) where
  μ : Measure Point
  finite : μ univ ≠ ⊤
  count : ℕ
  selector : Fin count → Selector
  covers : ∀ q : UnitSquare, q.closedTile ⊆ rect a b →
    threshold ≤ μ.real q.closedTile + ∑ j, (selector j).charge q

namespace StrictCover

variable {a b t x y : ℝ}

def total (D : StrictCover a b t) : ℝ := D.μ.real univ + ∑ j, (D.selector j).weight

def ofMeasure (μ : Measure Point) (hf : μ univ ≠ ⊤)
    (hc : ∀ q : UnitSquare, q.closedTile ⊆ rect a b → t ≤ μ.real q.closedTile) :
    StrictCover a b t where
  μ := μ
  finite := hf
  count := 0
  selector := Fin.elim0
  covers q hq := by simpa using hc q hq

@[simp] theorem total_ofMeasure (μ : Measure Point) (hf : μ univ ≠ ⊤)
    (hc : ∀ q : UnitSquare, q.closedTile ⊆ rect a b → t ≤ μ.real q.closedTile) :
    (ofMeasure μ hf hc).total = μ.real univ := by
  simp [total, ofMeasure, Finset.sum_of_isEmpty]

theorem capacity (D : StrictCover a b t) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x < a) (hb : y < b) :
    (packingNumber x y : ℝ) * t ≤ D.total := by
  obtain ⟨P⟩ := packingNumber_attained x y
  obtain ⟨tile, hc, hd⟩ := P.exists_closed_disjoint hx hy ha hb
  have hf (U : Set Point) : D.μ U ≠ ⊤ :=
    ((measure_mono (subset_univ U)).trans_lt (lt_top_iff_ne_top.mpr D.finite)).ne
  calc
    _ = ∑ _ : Fin (packingNumber x y), t := by simp
    _ ≤ ∑ i, (D.μ.real (tile i).closedTile + ∑ j, (D.selector j).charge (tile i)) :=
      Finset.sum_le_sum fun i _ => D.covers _ (hc i)
    _ ≤ D.total := by
      rw [Finset.sum_add_distrib, ← measureReal_iUnion_fintype hd
        (fun i => (tile i).isClosed_closedTile.measurableSet) (fun _ => hf _), Finset.sum_comm]
      exact add_le_add (measureReal_mono (subset_univ _) D.finite)
        (Finset.sum_le_sum fun j _ => (D.selector j).sum_le tile hd)

theorem minimumSide_eq {k n : ℕ} (D : StrictCover k k t) (ht : 0 ≤ t)
    (hn : n ≤ k ^ 2) (hm : D.total < n * t) : minimumSide n = k := by
  refine le_antisymm ((minimumSide_mono hn).trans_eq (minimumSide_sq k)) ?_
  by_contra! h
  obtain ⟨hx, hp⟩ := minimumSide_attained n
  have hnum := (nonempty_packing_iff hx hx).mp hp
  exact hm.not_ge ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnum) ht).trans
    (D.capacity hx hx h h))

end StrictCover
end Finite
end SquarePacking
