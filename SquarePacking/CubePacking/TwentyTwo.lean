module

public import SquarePacking.CubePacking.TwentyTwo.Cover
public import SquarePacking.CubePacking.Deficiency
public import SquarePacking.CubePacking.Normalization

/-! # Twenty-two unit cubes require a cube of side three -/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking

/-- A packing in any strictly smaller box has at most twenty-one unit cubes. -/
theorem card_le_twenty_one_of_side_lt_three {ι : Type*} [Fintype ι] {x : ℝ}
    (P : Packing ι x) (hx : 0 ≤ x) (hlt : x < 3) : Fintype.card ι ≤ 21 := by
  classical
  obtain ⟨y, _, hy, Q, hdis⟩ := Packing.exists_closed_disjoint P hx hlt
  have hmarks (i : ι) : ∃ m : TwentyTwo.Mark, TwentyTwo.point m ∈ (Q.tile i).closedTile := by
    apply TwentyTwo.twenty_one_point_lemma
    intro p hp
    have hc := Q.contained i hp
    exact ⟨hc.1, fun j => (hc.2 j).trans hy.le⟩
  choose m hm using hmarks
  have hinj : Function.Injective m := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) (hm i) (he ▸ hm j)
  simpa only [TwentyTwo.card_marks] using Fintype.card_le_of_injective m hinj

/-- Five deletions from the three-by-three-by-three grid still require side three. -/
theorem minimumSide_twenty_two : minimumSide 22 = 3 := by
  apply (minimumSide_eq_integer_iff (k := 3) (by decide) (by decide)).mpr
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ :=
    minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (k := 3) (by decide))
  have h := card_le_twenty_one_of_side_lt_three P hx hlt
  simpa only [Fintype.card_fin] using (show Fintype.card (Fin (strictPackingNumber 3)) < 22 from
    Nat.lt_succ_of_le h)

/-- The entire upper interval of grid counts has the same optimal side. -/
theorem minimumSide_eq_three_of_twenty_two_le {n : ℕ} (hlo : 22 ≤ n) (hhi : n ≤ 27) :
    minimumSide n = 3 :=
  le_antisymm ((minimumSide_mono hhi).trans_eq (minimumSide_cube 3))
    (minimumSide_twenty_two ▸ minimumSide_mono hlo)

theorem five_le_cStar_three : 5 ≤ cStar 3 :=
  (le_cStar_iff (by decide) (by decide)).mpr minimumSide_twenty_two

end SquarePacking.CubePacking
