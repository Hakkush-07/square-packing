module

public import SquarePacking.Finite.SixDeletions.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving the three-period wall into the board

Shift only the segments meeting the tile. Their translated indices lie
strictly between the fixed ends for grid lines and weakly between them
for interval endpoints. This includes tiles crossing a period boundary.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Layout

/-- A reference abscissa near 7 corresponds to one near n on the board. -/
def move (n : ℕ) (p : Point) : Point := (p.1 + (n - 7 : ℝ), p.2)

def moved (n i : ℕ) := i + 10 * n - 70

variable {a b n : ℕ} {S : Set Point}

private theorem moved_real (hn : 6 ≤ n) {i : ℕ} (hi : 60 ≤ i) :
    (moved n i : ℝ) = i + 10 * (n : ℝ) - 70 := by
  unfold moved
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

private theorem moved_phase (hn : 6 ≤ n) {i : ℕ} (hi : 60 ≤ i) :
    moved n i % 10 = i % 10 := by unfold moved; omega

private theorem shift_sum (hn : 6 ≤ n) (N M : ℕ) (f g : ℕ → ℝ)
    (valid : ∀ i < N, f i ≠ 0 → 60 ≤ i ∧ moved n i < M ∧ f i ≤ g (moved n i))
    (pos : ∀ i, 0 ≤ g i) :
    ∑ i ∈ Finset.range N, f i ≤ ∑ i ∈ Finset.range M, g i := by
  classical
  let U := (Finset.range N).filter fun i => f i ≠ 0
  have h (i) (hi : i ∈ U) :=
    valid i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
  have e : ∑ i ∈ U, f i = ∑ i ∈ Finset.range N, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hu
    exact not_not.mp fun ne => hu (Finset.mem_filter.mpr ⟨hi, ne⟩)
  rw [← e]
  refine Finset.sum_le_sum_of_injOn (moved n) ?_ ?_ (fun i hi => (h i hi).2.2)
    (fun i _ _ => pos i)
  · intro i hi j hj eq
    have := (h i hi).1
    have := (h j hj).1
    unfold moved at eq
    omega
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (h j hj).2.1

private theorem interval_index {j : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (mid : Middle a ((j + t) / 10)) : j < 10 * a ∧ 60 ≤ edge (10 * a) j := by
  have lo : 60 < j + 1 := by
    exact_mod_cast (show (60 : ℝ) < j + 1 by linarith [mid.1, ht.2])
  have hi : j + 60 < 10 * a := by
    exact_mod_cast (show (j : ℝ) + 60 < 10 * a by linarith [mid.2, ht.1])
  unfold edge
  omega

private theorem line_index {p : ℕ} (mid : Middle a ((p : ℝ) / 10)) :
    p < 10 * a + 1 ∧ 61 ≤ edge (10 * a + 1) p := by
  have lo : 60 < p := by exact_mod_cast (show (60 : ℝ) < p by linarith [mid.1])
  have hi : p + 60 < 10 * a := by
    exact_mod_cast (show (p : ℝ) + 60 < 10 * a by linarith [mid.2])
  unfold edge
  omega

private theorem along_le (D : Data) (hb : 14 ≤ b) (hn : 6 ≤ n)
    (mid : ∀ p ∈ S, Middle a p.1) :
    score 59 90 D.along (move n ⁻¹' S) ≤ D.value a b S := by
  let f (p j : ℕ) := (D.board a b p j : ℝ) * fraction S p j
  have pos (p j) : 0 ≤ f p j := mul_nonneg (Nat.cast_nonneg _) (fraction_nonneg ..)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show 59 ≤ 10 * b + 1 by omega))
    (fun p _ _ => Finset.sum_nonneg (fun j _ => pos p j)))
  refine Finset.sum_le_sum fun p hp => shift_sum hn _ _ _ _ ?_ (pos p)
  rw [Finset.mem_range] at hp
  intro j _ ne
  have h : 60 ≤ j ∧ j < 90 := by
    by_contra bad
    simp [Data.along, bad] at ne
  have e (t : ℝ) : move n (point p j t) = point p (moved n j) t := by
    simp only [move, point, moved_real hn h.1]
    congr 1
    ring
  have eq : fraction (move n ⁻¹' S) p j = fraction S p (moved n j) := by
    have he : part (move n ⁻¹' S) p j = part S p (moved n j) := by
      ext t
      simp only [part, mem_inter_iff, mem_preimage, e]
    rw [fraction, he]
    rfl
  obtain ⟨t, ht, hit⟩ := exists_hit (S := move n ⁻¹' S) (p := p) (j := j)
    (fun he => ne (by rw [he, mul_zero]))
  rw [mem_preimage, e] at hit
  obtain ⟨hi, depth⟩ := interval_index (j := moved n j) ht (mid _ hit)
  refine ⟨h.1, hi, ?_⟩
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (fraction_nonneg ..)
  apply Nat.cast_le.mpr
  simp only [Data.along, h, and_self, ↓reduceIte, Data.board, edge_near (n := 10 * b + 1)
    (i := p) (by omega) (by omega), depth, Data.H, moved_phase hn h.1]
  omega

private theorem across_le (D : Data) (hb : 14 ≤ b) (hn : 6 ≤ n)
    (mid : ∀ p ∈ S, Middle a p.1) :
    score 91 58 D.across (flip (move n ⁻¹' S)) ≤ D.value b a (flip S) := by
  let f (j p : ℕ) := (D.board b a p j : ℝ) * fraction (flip S) p j
  have pos (j p) : 0 ≤ f j p := mul_nonneg (Nat.cast_nonneg _) (fraction_nonneg ..)
  unfold Data.value score
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show 58 ≤ 10 * b by omega))
    (fun j _ _ => Finset.sum_nonneg (fun p _ => pos j p)))
  refine Finset.sum_le_sum fun j hj => shift_sum hn _ _ _ _ ?_ (pos j)
  rw [Finset.mem_range] at hj
  intro p _ ne
  have h : 60 ≤ p := by
    by_contra bad
    simp [Data.across, bad] at ne
  have e (t : ℝ) : move n (point p j t).swap = (point (moved n p) j t).swap := by
    simp only [move, point, Prod.swap_prod_mk, moved_real hn h]
    congr 1
    ring
  have eq : fraction (flip (move n ⁻¹' S)) p j = fraction (flip S) (moved n p) j := by
    have he : part (flip (move n ⁻¹' S)) p j = part (flip S) (moved n p) j := by
      ext t
      simp only [part, flip, mem_inter_iff, mem_preimage, e]
    rw [fraction, he]
    rfl
  obtain ⟨t, _, hit⟩ := exists_hit (S := flip (move n ⁻¹' S)) (p := p) (j := j)
    (fun he => ne (by rw [he, mul_zero]))
  change move n (point p j t).swap ∈ S at hit
  rw [e] at hit
  obtain ⟨hi, depth⟩ := line_index (p := moved n p) (mid _ hit)
  refine ⟨h, hi, ?_⟩
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (fraction_nonneg ..)
  apply Nat.cast_le.mpr
  simp only [Data.across, h, ↓reduceIte, Data.board, edge_near (n := 10 * b)
    (i := j) (by omega) (by omega), depth, Data.V, moved_phase hn h]
  omega

private theorem area_shift (hb : 14 ≤ b) (n : ℕ) (hs : MeasurableSet S)
    (pose : ∀ p ∈ S, Middle a p.1 ∧ p.2 < 7.55) :
    volume.real ((move n ⁻¹' S) ∩ patch 15 15) ≤ volume.real (S ∩ patch a b) := by
  have mp : MeasurePreserving (move n) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (n - 7 : ℝ)).prod
      (MeasurePreserving.id volume)
  apply area_mono
  rw [← mp.measure_preimage (hs.inter (patch_measurable a b)).nullMeasurableSet]
  apply measure_mono
  rintro p ⟨hp, _, hy⟩
  obtain ⟨⟨l, u⟩, v⟩ := pose (move n p) hp
  have bp : (14 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨hp, ⟨by linarith, by linarith⟩, hy.1, ?_⟩
  linarith

private theorem slide (D : Data) (hb : 14 ≤ b) (q : UnitSquare)
    (pose : ∀ p ∈ q.closedTile, Middle a p.1 ∧ p.2 ∈ Ico 0 7.55) :
    ∃ r : UnitSquare, r.closedTile ⊆ rect 15 15 ∧ r.center.1 ∈ Icc 7 8 ∧
      r.center.2 = q.center.2 ∧ D.refs.wall.real r.closedTile ≤ D.price a b q.closedTile := by
  let n := ⌊q.center.1⌋₊
  have hc : q.center ∈ q.closedTile := mem_of_sq_le (by simp)
  have gt : 6 < q.center.1 := (pose _ hc).1.1
  have hn : 6 ≤ n := Nat.le_floor (by norm_num; exact gt.le)
  have lo : (n : ℝ) ≤ q.center.1 := Nat.floor_le (by linarith)
  have hi : q.center.1 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  let r := q.translate ((7 : ℝ) - n, 0)
  have rx : r.center.1 ∈ Icc 7 8 := by
    change q.center.1 + (7 - (n : ℝ)) ∈ _
    constructor <;> linarith
  have ry : r.center.2 = q.center.2 := add_zero _
  have e : r.closedTile = move n ⁻¹' q.closedTile := by
    ext p
    have he : p - ((7 : ℝ) - n, 0) = move n p := by
      ext <;> simp [move]
      ring
    simp only [r, UnitSquare.mem_closedTile_translate, he, mem_preimage]
  refine ⟨r, ?_, rx, ry, ?_⟩
  · intro p hp
    have hx := abs_lt.mp (offset_lt hp).1
    rw [e] at hp
    have hy : p.2 ∈ Ico 0 7.55 := (pose _ hp).2
    exact ⟨⟨by linarith [rx.1], by linarith [rx.2]⟩, ⟨hy.1, by linarith [hy.2]⟩⟩
  · have mid (p) (hp : p ∈ q.closedTile) := (pose p hp).1
    rw [D.wall_real r.isClosed_closedTile.measurableSet, e]
    exact add_le_add (add_le_add (along_le D hb hn mid) (across_le D hb hn mid))
      (mul_le_mul_of_nonneg_left (area_shift hb n q.isClosed_closedTile.measurableSet
        (fun p hp => ⟨mid p hp, (pose p hp).2.2⟩)) (Nat.cast_nonneg _))

theorem wall_compare {D : Data} (h : D.Checked) (hb : 14 ≤ b) (q : UnitSquare)
    (j : Bool) (hq : q.closedTile ⊆ rect a b)
    (pose : ∀ p ∈ q.closedTile, Middle a p.1 ∧ depth b j p.2 < 7.55) :
    ∃ r : UnitSquare, r.closedTile ⊆ rect 15 15 ∧ r.center.1 ∈ Icc 7 8 ∧
      r.center.2 = depth b j q.center.2 ∧
      D.refs.wall.real r.closedTile ≤ D.price a b q.closedTile := by
  rw [← price_turn h q a b false j]
  apply slide D hb (turn q a b false j)
  intro p hp
  rw [turn_tile] at hp
  have hh := pose _ hp
  have hz := (depth_range j (hq hp).2).1
  simp only [view, Prod.map_fst, Prod.map_snd, depth_twice] at hh hz
  exact ⟨hh.1, hz, hh.2⟩

end Layout

end SquarePacking.Finite.SixDeletions
