module

public import SquarePacking.CubePacking.BoundaryArea
public import SquarePacking.CubePacking.Deficiency
public import SquarePacking.CubePacking.Normalization

/-! # The transfer inequality at side two -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking

/-- A strict packing below side two has at most five cubes. Its separated middle-plane
sections each have area at least `2/3` and lie in a square of area strictly below four. -/
theorem strictPackingNumber_two_le : strictPackingNumber 2 ≤ 5 := by
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hx₂⟩ :=
    minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (by decide : 0 < 2))
  obtain ⟨y, hy, hy₂, Q, hd⟩ := P.exists_closed_disjoint hx hx₂
  norm_num at hy₂
  have hbox (i) : (Q.tile i).closedTile ⊆ container 2 :=
    (Q.contained i).trans (Icc_subset_Icc le_rfl fun _ => hy₂.le)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (Q.tile i).two_thirds_le_midplane_area (hbox i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have htotal := Q.sum_sectionArea_le hy hd 1
  have hs : y ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hy₂ hy (by decide : 2 ≠ 0)
  have hlt : (strictPackingNumber 2 : ℝ) < 6 := by linarith
  have : strictPackingNumber 2 < 6 := by exact_mod_cast hlt
  omega

theorem cStar_transfer_two : (2 * SquarePacking.cStar 2 + 3) / 3 ≤ cStar 2 := by
  have h₂ := (SquarePacking.integerGrid 1 1).card_le_strictPackingNumber
    (k := 2) (by norm_num) (by norm_num)
  norm_num at h₂
  have hp := SquarePacking.packingDeficiency_eq_cStar_add_one (by decide : 0 < 2)
  unfold SquarePacking.packingDeficiency at hp
  have hc := strictPackingNumber_two_le
  unfold cStar packingDeficiency
  norm_num at hp ⊢
  omega

end SquarePacking.CubePacking
