module

public import SquarePacking.Piercing.Eleven.Selection
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Choose

/-! # Reduction to at most one outer coordinate

Reflect each coordinate so that a centre between the two marking planes
has nonpositive coordinate, and any centre beyond the planes has positive
coordinate. Two outer coordinates give a chord through the inner box of
the tile. Three put the nearest corner in that box.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Eleven

private theorem reflect_coord (x : ℝ) :
    ∃ s : ℝ, |s| = 1 ∧ ((-0.354 ≤ s * x ∧ s * x ≤ 0) ∨ 0.354 ≤ s * x) := by
  rcases le_total 0 x with hx | hx
  · rcases le_total x 0.354 with h | h
    · exact ⟨-1, by norm_num, .inl (by constructor <;> linarith)⟩
    · exact ⟨1, by norm_num, .inr (by linarith)⟩
  · rcases le_total (-0.354) x with h | h
    · exact ⟨1, by norm_num, .inl (by constructor <;> linarith)⟩
    · exact ⟨-1, by norm_num, .inr (by linarith)⟩

/-- The eight corners and three edge midpoints hit every closed unit cube,
including all translations and all orthogonal frames. -/
theorem hit (q : HypercubePacking.UnitCube 3)
    (hq : q.closedTile ⊆ HypercubePacking.container 3 2.708) :
    ∃ k, mark k ∈ q.closedTile := by
  by_contra! missing
  choose s hs pos using fun i : Axis => reflect_coord (q.center i - 1.354)
  let C := fun i : Axis => s i * (q.center i - 1.354)
  have miss (p : Equiv.Perm Axis) := miss_of_no_mark missing p hs C (fun _ => rfl)
  have between (i : Axis) (hi : C i ≤ 0) : -0.354 ≤ C i ∧ C i ≤ 0 :=
    (pos i).resolve_right (by change ¬0.354 ≤ C i; linarith only [hi])
  let p := Tuple.sortDesc C
  have sorted : Antitone (C ∘ p) := Tuple.antitone_sortDesc C
  by_cases hx : C (p 0) ≤ 0
  · apply select_inner (C := C) ((tile_frame q).signed_permutation (Equiv.refl Axis) hs) miss
    intro i
    obtain ⟨j, rfl⟩ := p.surjective i
    exact between _ ((sorted (Fin.zero_le j)).trans hx)
  let R := signedRows q.heightRow p s
  have hr : IsFrame R := (tile_frame q).signed_permutation p hs
  have bounds (i : Axis) (hi : ¬C (p i) ≤ 0) :
      0 ≤ C (p i) - 0.354 ∧ C (p i) - 0.354 ≤ margin R i := by
    have lo : 0.354 ≤ C (p i) := (pos (p i)).resolve_left (fun h => hi h.2)
    refine ⟨sub_nonneg.mpr lo, ?_⟩
    have hw : width R i = width q.heightRow (p i) := by
      simp [width, R, signedRows, abs_mul, hs]
    have h := q.height_center_bounds hq (p i)
    change width q.heightRow (p i) / 2 ≤ q.center (p i) ∧
      q.center (p i) ≤ 2.708 - width q.heightRow (p i) / 2 at h
    rw [margin, hw, sub_le_iff_le_add, ← abs_of_pos (lt_of_not_ge hi)]
    unfold C
    rw [abs_mul, hs, one_mul, abs_le]
    constructor <;> linarith only [h.1, h.2]
  have bx := bounds 0 hx
  by_cases hy : C (p 1) ≤ 0
  · have by' := between _ hy
    have bz := between _ ((sorted (by decide : (1 : Axis) ≤ 2)).trans hy)
    exact (miss p).outer hr bx.1 bx.2 by'.1 by'.2 bz.1 bz.2
  have bound (i : Axis) (hi : ¬C (p i) ≤ 0) : |C (p i) - 0.354| ≤ margin R i := by
    rw [abs_of_nonneg (bounds i hi).1]
    exact (bounds i hi).2
  have corner (z : ℝ) (hz : |z| = 0.354) :=
    (miss p).corners 0.354 0.354 z (by norm_num) (by norm_num) hz
  by_cases hz : C (p 2) ≤ 0
  · have bz := between _ hz
    rcases sharp_chord_hits hr (bound 0 hx) (bound 1 hy)
        (show 0 ≤ C (p 2) - (-0.354) by linarith only [bz.1])
        (show C (p 2) - (-0.354) ≤ 0.708 by linarith only [hz])
        (by linarith only [sharp_bounds.1]) with hit | hit
    · exact corner (-0.354) (by norm_num) hit
    · rw [show C (p 2) - (-0.354) - 0.708 = C (p 2) - 0.354 by ring] at hit
      exact corner 0.354 (by norm_num) hit
  exact corner 0.354 (by norm_num) (inside_inner hr (bound 0 hx) (bound 1 hy) (bound 2 hz))

end SquarePacking.Piercing.Eleven
