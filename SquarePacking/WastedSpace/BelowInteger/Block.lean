module

public import SquarePacking.WastedSpace.BelowInteger.BlockColumns
public import SquarePacking.WastedSpace.BelowInteger.BlockRows
import Mathlib.Tactic.Linarith

/-! # The negative-tilt block

Index the squares by a P by M rectangle. All indices from the start of
a column upwards belong to that column. The complementary indices remain
in their original upright rows. The same packing fits both exits.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase Deficiency.Coefficients.Blocks

variable {s g z χ : ℝ} {B M P : ℕ} {X : ℝ → ℝ} {A : Set ℝ}

private theorem separate (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (cut : Rising X s g B) {i j k l : ℕ} (ip : i < P) (jm : j < M) (lm : l < M)
    (on : start M B (Z z g) i ≤ j) (off : skip P B (Z z g) l ≤ k) {p : Point}
    (h : p ∈ (tilted g s (start M B (Z z g) i) i j).openTile)
    (h' : p ∈ (upright g X (skip P B (Z z g) l) k l).openTile) : False := by
  obtain ⟨_,right,bottom,_⟩ := column_bounds hg on jm h
  obtain ⟨left,top⟩ := row_left hg cut off h'
  have active : start M B (Z z g) i ≤ l :=
    Nat.lt_succ_iff.mp (by exact_mod_cast bottom.trans top)
  have idx : (i : ℝ) + 1 ≤ skip P B (Z z g) l := by
    exact_mod_cast (incidence (Z_pos hz hg hd) ip lm).mp active
  linarith only [left,right,mul_le_mul_of_nonneg_right idx (pitch_pos g).le]

/-- Even the smaller of the two exits accommodates all P M squares.
The left cut may bend arbitrarily below B within the given slope bounds. -/
theorem pack_clipped (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (cut : Rising X s g B) (roof : required z g M B ≤ χ + z * s)
    (P : ℕ) (zero : 0 ∈ A) (tilt : -Real.arctan g ∈ A) :
    Fits A (region χ z X (clipped X z g B P)) (P * (M : ℝ)) := by
  let J := start M B (Z z g)
  let R := skip P B (Z z g)
  let tile (v : Fin P × Fin M) :=
    if J v.1 ≤ v.2.val then tilted g s (J v.1) v.1 v.2 else upright g X (R v.2) v.1 v.2
  have rest (i : Fin P) (j : Fin M) (off : ¬ J i ≤ j.val) : R j ≤ i.val :=
    le_of_not_gt fun h => off ((incidence (Z_pos hz hg hd) i.isLt j.isLt).mpr h)
  apply Fits.of_family tile (by simp)
  · intro v
    unfold tile
    split
    · exact tilt
    · exact zero
  · rintro ⟨i,j⟩ p h
    simp only [tile] at h
    split at h
    · exact column_inside hz hg hd cut roof i.isLt j.isLt (by assumption) h
    · exact row_inside hz hg hd cut roof i.isLt j.isLt (rest i j (by assumption)) h
  rintro ⟨i,j⟩ ⟨k,l⟩ p hi hk
  simp only [tile] at hi hk
  split at hi <;> split at hk
  · obtain ⟨a,b⟩ := tilted_unique (J := J) hi hk
    exact Prod.ext (Fin.ext a) (Fin.ext b)
  · exact (separate hz hg hd cut i.isLt j.isLt l.isLt (by assumption)
      (rest k l (by assumption)) hi hk).elim
  · exact (separate hz hg hd cut k.isLt l.isLt j.isLt (by assumption)
      (rest i j (by assumption)) hk hi).elim
  · obtain ⟨a,b⟩ := upright_unique (R := R) hi hk
    exact Prod.ext (Fin.ext a) (Fin.ext b)

/-- The same count at the ordinary exit, ready to continue with another block. -/
theorem pack_ordinary (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (cut : Rising X s g B) (roof : required z g M B ≤ χ + z * s)
    (P : ℕ) (zero : 0 ∈ A) (tilt : -Real.arctan g ∈ A) :
    Fits A (region χ z X (ordinary X z g B P)) (P * (M : ℝ)) := by
  apply (pack_clipped hz hg hd cut roof P zero tilt).mono _ le_rfl
  exact fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le (min_le_left ..)⟩

end SquarePacking.WastedSpace.BelowInteger.Block
