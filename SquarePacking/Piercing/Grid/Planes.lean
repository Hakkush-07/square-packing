module

public import SquarePacking.CubePacking.Geometry.WallScalar

/-! # The grid at spacing 1 / √2

Use the same grid throughout the interval of admissible side lengths. Its first
and last planes are one unit from the walls of the largest container. Any mark
hitting a tile of a smaller container automatically belongs to that container.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Grid

open HypercubePacking CubePacking.TwentyTwo

variable {d m : ℕ}

/-- The first plane is at one and successive planes are a half-diagonal apart. -/
def plane (i : Fin m) : ℝ := 1 + (i.val : ℝ) * halfDiagonal

def mark (v : Fin d → Fin m) : HypercubePacking.Point d := fun i => plane (v i)

/-- Convert a hit by an indexed grid mark to a bound on the finite piercing set. -/
theorem finite_grid {L : ℝ}
    (hit : ∀ q : UnitCube d, q.closedTile ⊆ container d L →
      ∃ v : Fin d → Fin m, mark v ∈ q.closedTile) :
    ∃ S : Finset (HypercubePacking.Point d), S.card ≤ m ^ d ∧
      ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ S, p ∈ q.closedTile := by
  classical
  refine ⟨Finset.univ.image (mark (d := d) (m := m)), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro q hq
    obtain ⟨v, hv⟩ := hit q hq
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v), hv⟩

/-- Reflect a coordinate so that the nearest plane has nonnegative signed
offset u. Either that plane is within the wall margin or the next plane is
also available, at signed offset u − 1 / √2. -/
theorem signed_axis (hm : 1 ≤ m) {L c w : ℝ}
    (hl : L ≤ 2 + ((m : ℝ) - 1) / Real.sqrt 2) (hc : w / 2 ≤ c ∧ c ≤ L - w / 2) :
    ∃ s u : ℝ, |s| = 1 ∧ 0 ≤ u ∧ (∃ i : Fin m, plane i - c = -s * u) ∧
      (u ≤ 1 - w / 2 ∨
        (u ≤ halfDiagonal / 2 ∧ ∃ i : Fin m, plane i - c = -s * (u - halfDiagonal))) := by
  have span : ((m : ℝ) - 1) / Real.sqrt 2 = ((m : ℝ) - 1) * halfDiagonal := by
    apply (div_eq_iff root_pos.ne').mpr
    change _ = _ * (rootTwo / 2) * rootTwo
    linear_combination -((m : ℝ) - 1) / 2 * root_sq
  rw [span] at hl
  by_cases hleft : c ≤ 1
  · refine ⟨-1, 1 - c, by norm_num, sub_nonneg.mpr hleft, ⟨⟨0, hm⟩, ?_⟩,
      Or.inl (by linarith only [hc.1])⟩
    simp [plane]
  by_cases hright : 1 + ((m : ℝ) - 1) * halfDiagonal ≤ c
  · refine ⟨1, c - (1 + ((m : ℝ) - 1) * halfDiagonal), by norm_num,
      sub_nonneg.mpr hright, ⟨⟨m - 1, by omega⟩, ?_⟩, Or.inl (by linarith only [hc.2, hl])⟩
    simp only [plane, Nat.cast_sub hm, Nat.cast_one]
    ring
  let k := ⌊(c - 1) / halfDiagonal⌋₊
  have hk : (k : ℝ) ≤ (c - 1) / halfDiagonal :=
    Nat.floor_le (div_nonneg (by linarith only [hleft]) half_pos.le)
  have hlo := (le_div_iff₀ half_pos).mp hk
  have hhi : c - 1 < ((k : ℝ) + 1) * halfDiagonal :=
    (div_lt_iff₀ half_pos).mp (Nat.lt_floor_add_one _)
  have hkm : (k : ℝ) < (m : ℝ) - 1 :=
    lt_of_le_of_lt hk ((div_lt_iff₀ half_pos).mpr (by linarith only [hright]))
  have hstep : k + 1 < m := by exact_mod_cast (lt_sub_iff_add_lt.mp hkm)
  let i : Fin m := ⟨k, by omega⟩
  let j : Fin m := ⟨k + 1, hstep⟩
  have hlow : plane i ≤ c := by simp only [plane, i]; linarith only [hlo]
  have hhigh : c ≤ plane j := by
    simp only [plane, j, Nat.cast_add, Nat.cast_one]
    linarith only [hhi]
  have he : plane j = plane i + halfDiagonal := by simp [plane, i, j]; ring
  rcases le_total (c - plane i) (plane j - c) with h | h
  · refine ⟨1, c - plane i, by norm_num, sub_nonneg.mpr hlow, ⟨i, by ring⟩,
      Or.inr ⟨by linarith only [he, h], j, by linarith only [he]⟩⟩
  · refine ⟨-1, plane j - c, by norm_num, sub_nonneg.mpr hhigh, ⟨j, by ring⟩,
      Or.inr ⟨by linarith only [he, h], i, by linarith only [he]⟩⟩

end SquarePacking.Piercing.Grid
