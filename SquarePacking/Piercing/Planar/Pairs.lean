module

public import SquarePacking.Piercing.Planar.Pairs.Budget
public import SquarePacking.Piercing.Planar.Pairs.Frames
public import SquarePacking.Piercing.Density
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A strict lower bound from just three orientations

This argument uses only translates of squares in the three fixed frames
0°, 30° and −30°. It does not require a triangulation or a local estimate
for Delaunay triangles.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Filter Topology

/-- At least 0.003 of the combined covered area is redundant per removed mark.
The disk area bound controls how many marks can survive. -/
theorem three_frame_bound {L : ℝ} (hL : 2 ≤ L) :
    3 * (L - 2) ^ 2 ≤ 2.997 * closedNumber 2 L +
      0.003 * ((L + 1.14) ^ 2 / (Real.pi * 0.57 ^ 2)) := by
  classical
  obtain ⟨T, hit, hc⟩ := closedNumber_attained 2 L
  let S := T.filter (· ∈ container 2 L)
  have sub : ∀ p ∈ S, p ∈ container 2 L := fun _ h => (Finset.mem_filter.mp h).2
  have hs : IsUnavoidable L S := by
    intro q hq
    obtain ⟨p, hp, ht⟩ := hit q hq
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hq ht⟩, ht⟩
  have total : 3 * (L - 2) ^ 2 ≤ areaSum frames S := by
    rw [areaSum, Fin.sum_univ_three]
    linarith only [region_ge (frames 0) hL hs, region_ge (frames 1) hL hs,
      region_ge (frames 2) hL hs]
  have count : (S.card : ℝ) ≤ closedNumber 2 L :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq hc)
  exact (total.trans (area_budget frames close_frame (by linarith) sub)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left count (by norm_num)) _)

/-- Strict growth between dimensions one and two, independent of the
proposed sharp lower bound. -/
theorem density_lower : 1.000019 ≤ density 2 := by
  have limit (a : ℝ) : Tendsto (fun L : ℝ => (1 + a / L) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.const_div_atTop a)).pow 2
  have h : 3 * (1 : ℝ) ≤ 2.997 * density 2 + 0.003 * (1 / (Real.pi * 0.57 ^ 2)) := by
    refine le_of_tendsto_of_tendsto ((limit (-2)).const_mul 3)
      (((tendsto_closed_density 2).const_mul 2.997).add
        (((limit 1.14).div_const (Real.pi * 0.57 ^ 2)).const_mul 0.003)) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hl
    have hp : 0 < L := by linarith
    have hn := div_le_div_of_nonneg_right (three_frame_bound hl) (sq_nonneg L)
    have div (a : ℝ) : 1 + a / L = (L + a) / L := by rw [add_div, div_self hp.ne']
    rw [div, div, div_pow, div_pow, ← sub_eq_add_neg]
    convert hn using 1 <;> ring
  have cap : 1 / (Real.pi * 0.57 ^ 2) ≤ (0.981 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d4]
  linarith only [h, cap]

theorem density_one_lt_two : density 1 < density 2 := by
  rw [density_one]
  exact lt_of_lt_of_le (by norm_num) density_lower

end SquarePacking.Piercing.Planar
