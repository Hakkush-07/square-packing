module

public import SquarePacking.Piercing.Density.Translation
import SquarePacking.HypercubePacking.WallFrame
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Piercing with overlapping boxes

A unit hypercube has width at most √d along each axis. Put the lower endpoint
of each of its projections in a grid interval of length a - √d. The entire
cube fits in the box of side a starting at the chosen grid corner.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking Finset

variable {d m : ℕ} {a L : ℝ}

/-- Assign the right endpoint of the full interval to its last cell. -/
private theorem cell {u h : ℝ} (hh : 0 < h) (hm : 0 < m) (hu : 0 ≤ u)
    (hu' : u ≤ (m : ℝ) * h) :
    ∃ j : Fin m, (j.val : ℝ) * h ≤ u ∧ u ≤ ((j.val : ℝ) + 1) * h := by
  rcases hu'.eq_or_lt with he | he
  · refine ⟨⟨m - 1, by omega⟩, ?_⟩
    simp only [Nat.cast_sub hm, Nat.cast_one]
    constructor <;> linarith only [he, hh]
  · have hj : ⌊u / h⌋₊ < m := by
      exact_mod_cast (Nat.floor_le (div_nonneg hu hh.le)).trans_lt ((div_lt_iff₀ hh).mpr he)
    exact ⟨⟨_, hj⟩, (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hu hh.le)),
      ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)).le⟩

private theorem width_bound (q : UnitCube d) (i : Fin d) :
    ∑ j, |q.heightRow i j| ≤ Real.sqrt d := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin d => (1 : ℝ))
    (fun j => |q.heightRow i j|)
  simpa [sq_abs, q.sum_sq_heightRow] using h

private theorem within_width (q : UnitCube d) (i : Fin d)
    {p : HypercubePacking.Point d} (hp : p ∈ q.closedTile) :
    |p i - q.center i| ≤ (∑ j, |q.heightRow i j|) / 2 := by
  rw [q.height_from_coord, Finset.sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (UnitCube.mem_closedTile.mp hp j) (abs_nonneg _)

/-- Let u be the lower corner of the axis-aligned bounding box. Any translate
whose step cell contains u places a mark in the tile. -/
theorem translated_hit {S : Finset (HypercubePacking.Point d)} (hS : IsUnavoidable a S)
    (q : UnitCube d) :
    ∃ u : HypercubePacking.Point d,
      (∀ L, q.closedTile ⊆ container d L → u ∈ container d L) ∧
      ∀ v : HypercubePacking.Point d, u - v ∈ container d (a - Real.sqrt d) →
        ∃ p ∈ S, p + v ∈ q.closedTile := by
  let u (i : Fin d) := q.center i - (∑ j, |q.heightRow i j|) / 2
  refine ⟨u, ?_, ?_⟩
  · intro L hq
    have h (i : Fin d) := q.height_center_bounds hq i
    refine ⟨fun i => sub_nonneg.mpr (h i).1, fun i => ?_⟩
    exact (sub_le_self _ (by positivity)).trans ((h i).2.trans (sub_le_self _ (by positivity)))
  · intro v hv
    have inside : (q.translate (-v)).closedTile ⊆ container d a := by
      intro p hp
      rw [UnitCube.mem_translate_closed, sub_neg_eq_add] at hp
      have bound (i : Fin d) : p i ∈ Set.Icc (0 : ℝ) a := by
        have hl : 0 ≤ u i - v i := hv.1 i
        have hu : u i - v i ≤ a - Real.sqrt d := hv.2 i
        obtain ⟨h₁, h₂⟩ := abs_le.mp (within_width q i hp)
        simp only [u, Pi.add_apply] at hl hu h₁ h₂
        constructor <;> linarith only [hl, hu, h₁, h₂, width_bound q i]
      exact ⟨fun i => (bound i).1, fun i => (bound i).2⟩
    obtain ⟨p, hp, hit⟩ := hS _ inside
    rw [UnitCube.mem_translate_closed, sub_neg_eq_add] at hit
    exact ⟨p, hp, hit⟩

/-- Translate an optimal side-a piercing set to the m^d boxes.
Coincident marks only reduce the number of points needed. -/
theorem closedNumber_le_boxes (d : ℕ) {a L : ℝ} {m : ℕ} (ha : Real.sqrt (d : ℝ) < a)
    (hm : 0 < m) (hl : L ≤ (m : ℝ) * (a - Real.sqrt (d : ℝ))) :
    closedNumber d L ≤ m ^ d * closedNumber d a := by
  obtain ⟨S, hS, hc⟩ := closedNumber_attained d a
  let offset (v : Fin d → Fin m) : HypercubePacking.Point d :=
    fun i => ((v i).val : ℝ) * (a - Real.sqrt d)
  let mark (b : (Fin d → Fin m) × S) := b.2.val + offset b.1
  refine (closedNumber_le_of_cover mark ?_).trans_eq (by simp [hc])
  intro q hq
  obtain ⟨u, hu, cover⟩ := translated_hit hS q
  choose v hlo hhi using fun i => cell (sub_pos.mpr ha) hm
    (show 0 ≤ u i from (hu L hq).1 i) (((hu L hq).2 i).trans hl)
  obtain ⟨p, hp, hit⟩ := cover (offset v) (by
    refine ⟨fun i => sub_nonneg.mpr (hlo i), fun i => ?_⟩
    change u i - (↑(v i).val : ℝ) * (a - Real.sqrt d) ≤ a - Real.sqrt d
    linarith only [hhi i])
  exact ⟨(v, ⟨p, hp⟩), hit⟩

end SquarePacking.Piercing
