module

public import SquarePacking.Deficiency.StripCover.Holes
public import SquarePacking.Deficiency.StripCover.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chords on a block of consecutive rows

Test exactly half of each row. Select by centers with a one-unit
margin, then use a second unit to contain every selected square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

variable {a h k n : ℕ}

def rows (a h : ℕ) := Icc (a : ℝ) (a + h)
def padded (a h : ℕ) := Icc ((a : ℝ) - 2) (a + h + 2)

def stripTiles (P : Packing (Fin n) k k) (a h : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (P.tile i).center.2 ∈ Icc ((a : ℝ) - 1) (a + h + 1)

private theorem middle_mono {i j : ℕ} (le : i ≤ j) : middleHeights i ⊆ middleHeights j := by
  intro y hy
  obtain ⟨r, hr⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨r.castLE le, hr⟩

private theorem test_rows (a h : ℕ) :
    ∃ T, MeasurableSet T ∧ T ⊆ middleHeights (a + h) ∧ T ⊆ rows a h ∧
      volume.real T = h / 2 := by
  refine ⟨middleHeights (a + h) \ middleHeights a,
    (measurableSet_middleHeights _).diff (measurableSet_middleHeights _), sdiff_subset, ?_, ?_⟩
  · rintro y ⟨hy, out⟩
    have upper := (middleHeights_subset _ hy).2
    rw [Nat.cast_add] at upper
    obtain ⟨r, hr⟩ := mem_iUnion.mp hy
    have le : a ≤ r.val :=
      le_of_not_gt fun lt => out (mem_iUnion.mpr ⟨⟨r.val, lt⟩, hr⟩)
    exact ⟨by linarith [hr.1, (Nat.cast_le.mpr le : (a : ℝ) ≤ r.val)], upper⟩
  · rw [measureReal_sdiff (middle_mono (Nat.le_add_right a h)) (measurableSet_middleHeights _)
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (middleHeights_subset _))),
      measureReal_middleHeights, measureReal_middleHeights, Nat.cast_add]
    ring

theorem center_bounds {q : UnitSquare} {p : Point} (hp : p ∈ q.openTile) :
    |p.1 - q.center.1| < 1 ∧ |p.2 - q.center.2| < 1 := by
  let c := Complex.measurableEquivRealProd.symm
  have h : dist (c p) (c q.center) < 1 := q.closedTile_subset_disk (q.openTile_subset_closedTile hp)
  rw [dist_eq_norm] at h
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h, (Complex.abs_im_le_norm _).trans_lt h⟩

private theorem height {q : UnitSquare} {y : ℝ} (hy : 0 < q.chordLength y) :
    |y - q.center.2| < 1 := by
  obtain ⟨x, hx⟩ : (q.chordSection y).Nonempty := by
    by_contra! he
    simp [UnitSquare.chordLength, he] at hy
  exact (center_bounds (p := (x, y)) hx).2

theorem stripTiles_cover {P : Packing (Fin n) k k} {i : Fin n} (hi : i ∈ stripTiles P a h)
    {p : Point} (hp : p ∈ (P.tile i).openTile) : p.2 ∈ padded a h := by
  obtain ⟨l, r⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨u, v⟩ := abs_lt.mp (center_bounds hp).2
  exact ⟨by linarith, by linarith⟩

theorem stripTiles_hit {P : Packing (Fin n) k k} {i : Fin n} {y : ℝ}
    (hy : y ∈ rows a h) (pos : 0 < (P.tile i).chordLength y) : i ∈ stripTiles P a h := by
  obtain ⟨u, v⟩ := abs_lt.mp (height pos)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    obtain ⟨l, r⟩ := hy
    exact ⟨by linarith, by linarith⟩⟩

/-- A visible inclination is necessary even when the shortening is arbitrarily small.
The selection and the tested heights depend only on the block. -/
theorem block_peak_on :
    ∃ C > (0 : ℝ), ∀ {k n a h : ℕ} (P : Packing (Fin n) k k),
      ShortOn P (stripTiles P a h) → a + h ≤ k → ∀ {M : ℝ} {e : Fin n → ℝ},
      let S := stripTiles P a h
      (∀ i ∈ S, (P.tile i).inclination ≤ 1 / 16) →
      0 ≤ M → (∀ i ∈ S, 0 ≤ e i) → (∀ i ∈ S, (P.tile i).inclination ≤ M + e i) →
      h / 2 ≤ holeArea P (rows a h) + (∑ i ∈ S, (P.tile i).inclination ^ 2) +
        2 * (∑ i ∈ S, e i) + 2 * M * (h + 4) * (C * P.waste ^ (5 / 3 : ℝ)) := by
  obtain ⟨C, pos, bound⟩ := local_peak_on
  refine ⟨C, pos, ?_⟩
  intro k n a h P hc le M e S small nm ne hi
  obtain ⟨T, mt, mid, sub, exact_size⟩ := test_rows a h
  have inside := mid.trans (middle_mono le)
  have ft : volume T ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sub)
  have sup (i) (si : i ∈ S) (y) (hy : 0 < (P.tile i).chordLength y) : y ∈ padded a h := by
    obtain ⟨l, r⟩ := (Finset.mem_filter.mp si).2
    obtain ⟨u, v⟩ := abs_lt.mp (height hy)
    exact ⟨by linarith, by linarith⟩
  have lower := bound P hc mt ft inside (show MeasurableSet (padded a h) from measurableSet_Icc)
    measure_Icc_lt_top.ne sup small nm ne hi
  have size : volume.real (padded a h) = h + 4 := by
    rw [padded, Real.volume_real_Icc, max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) h])]
    ring
  unfold S at lower ⊢
  rw [chord_deficit P mt (inside.trans (middleHeights_subset _))
    (fun _ _ hy => stripTiles_hit (sub hy)), size, exact_size] at lower
  linarith only [lower, holeArea_mono P sub]

theorem block_peak :
    ∃ C > (0 : ℝ), ∀ {k n a h : ℕ} (P : Packing (Fin n) k k), 0 < k →
      P.StrictlyCompressed → a + h ≤ k → ∀ {M : ℝ} {e : Fin n → ℝ},
      let S := stripTiles P a h
      (∀ i ∈ S, (P.tile i).inclination ≤ 1 / 16) →
      0 ≤ M → (∀ i ∈ S, 0 ≤ e i) → (∀ i ∈ S, (P.tile i).inclination ≤ M + e i) →
      h / 2 ≤ holeArea P (rows a h) + (∑ i ∈ S, (P.tile i).inclination ^ 2) +
        2 * (∑ i ∈ S, e i) + 2 * M * (h + 4) * (C * P.waste ^ (5 / 3 : ℝ)) := by
  obtain ⟨C, pc, use⟩ := block_peak_on
  exact ⟨C, pc, fun P hk hc => use P (short_on hk hc _)⟩

end SquarePacking.Deficiency.StripCover
