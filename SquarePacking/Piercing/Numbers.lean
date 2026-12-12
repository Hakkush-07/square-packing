module

public import SquarePacking.Piercing.Compactness
public import SquarePacking.Piercing.Finite
public import SquarePacking.HypercubePacking.Deficiency

/-! # Closed and interior piercing numbers

The admissible tiles are the same for both problems. Only the convention
for a successful hit changes. The minima are attained by finite sets.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking

variable {d : ℕ} {L x : ℝ} {S : Finset (Point d)}

/-- Every placement has a mark, possibly on its boundary. -/
def IsUnavoidable (L : ℝ) (S : Finset (Point d)) : Prop :=
  ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ S, p ∈ q.closedTile

/-- Every placement has a mark strictly inside the tile. -/
def IsInteriorUnavoidable (L : ℝ) (S : Finset (Point d)) : Prop :=
  ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ S, p ∈ q.openTile

theorem IsInteriorUnavoidable.closed (h : IsInteriorUnavoidable L S) : IsUnavoidable L S := by
  intro q hq
  obtain ⟨p, hp, hit⟩ := h q hq
  exact ⟨p, hp, q.openTile_subset_closedTile hit⟩

/-- Minimum number of marks meeting every closed tile. -/
def closedNumber (d : ℕ) (L : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset (Point d), IsUnavoidable L S ∧ S.card = n}

/-- Minimum number of marks meeting the interior of every tile. -/
def interiorNumber (d : ℕ) (L : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset (Point d), IsInteriorUnavoidable L S ∧ S.card = n}

theorem closedNumber_attained (d : ℕ) (L : ℝ) :
    ∃ S : Finset (Point d), IsUnavoidable L S ∧ S.card = closedNumber d L := by
  obtain ⟨S, h⟩ := exists_interior_cover d L
  exact Nat.sInf_mem (s := {n | ∃ T : Finset (Point d), IsUnavoidable L T ∧ T.card = n})
    ⟨_, S, IsInteriorUnavoidable.closed h, rfl⟩

theorem interiorNumber_attained (d : ℕ) (L : ℝ) :
    ∃ S : Finset (Point d), IsInteriorUnavoidable L S ∧ S.card = interiorNumber d L := by
  obtain ⟨S, h⟩ := exists_interior_cover d L
  exact Nat.sInf_mem (s := {n | ∃ T : Finset (Point d), IsInteriorUnavoidable L T ∧ T.card = n})
    ⟨_, S, h, rfl⟩

theorem IsUnavoidable.bound (h : IsUnavoidable L S) : closedNumber d L ≤ S.card :=
  Nat.sInf_le (s := {n | ∃ T : Finset (Point d), IsUnavoidable L T ∧ T.card = n}) ⟨S, h, rfl⟩

theorem IsInteriorUnavoidable.bound (h : IsInteriorUnavoidable L S) :
    interiorNumber d L ≤ S.card :=
  Nat.sInf_le (s := {n | ∃ T : Finset (Point d), IsInteriorUnavoidable L T ∧ T.card = n})
    ⟨S, h, rfl⟩

theorem closedNumber_le_interiorNumber (d : ℕ) (L : ℝ) :
    closedNumber d L ≤ interiorNumber d L := by
  obtain ⟨_, h, hc⟩ := interiorNumber_attained d L
  exact h.closed.bound.trans_eq hc

theorem closedNumber_mono (d : ℕ) : Monotone (closedNumber d) := by
  intro x y hxy
  obtain ⟨S, h, hc⟩ := closedNumber_attained d y
  have hx : IsUnavoidable x S := fun q hq =>
    h q (hq.trans (Set.Icc_subset_Icc le_rfl (fun _ => hxy)))
  exact hx.bound.trans_eq hc

theorem interiorNumber_mono (d : ℕ) : Monotone (interiorNumber d) := by
  intro x y hxy
  obtain ⟨S, h, hc⟩ := interiorNumber_attained d y
  have hx : IsInteriorUnavoidable x S := fun q hq =>
    h q (hq.trans (Set.Icc_subset_Icc le_rfl (fun _ => hxy)))
  exact hx.bound.trans_eq hc

/-- One mark is necessary whenever a single tile fits. -/
theorem one_le_closedNumber (d : ℕ) (hL : 1 ≤ L) : 1 ≤ closedNumber d L := by
  obtain ⟨S, h, hc⟩ := closedNumber_attained d L
  let P := integerGrid d 1
  let i : Fin d → Fin 1 := fun _ => 0
  have hq : (P.tile i).closedTile ⊆ container d L :=
    (P.contained i).trans (Set.Icc_subset_Icc le_rfl (fun _ => by simpa using hL))
  obtain ⟨p, hp, _⟩ := h _ hq
  rw [← hc]
  exact Finset.card_pos.mpr ⟨p, hp⟩

/-- For indexed constructions, coincidences between marks cost nothing. -/
theorem closedNumber_le_of_cover {α : Type*} [Fintype α] (point : α → Point d)
    (cover : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ j, point j ∈ q.closedTile) :
    closedNumber d L ≤ Fintype.card α := by
  classical
  have h : IsUnavoidable L (Finset.univ.image point) := by
    intro q hq
    obtain ⟨j, hj⟩ := cover q hq
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  exact h.bound.trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- A closed hitting set counts tiles at any strictly smaller side. -/
theorem packing_le_closedNumber {ι : Type*} [Fintype ι] (P : Packing d ι x)
    (hx : 0 ≤ x) (hlt : x < L) : Fintype.card ι ≤ closedNumber d L := by
  obtain ⟨S, h, hc⟩ := closedNumber_attained d L
  exact (card_le_of_finset P hx hlt S h).trans_eq hc

/-- For interior hits the packing may use the full side. -/
theorem packing_le_interiorNumber {ι : Type*} [Fintype ι] (P : Packing d ι L) :
    Fintype.card ι ≤ interiorNumber d L := by
  obtain ⟨S, h, hc⟩ := interiorNumber_attained d L
  choose p hp hit using fun i => h _ (P.contained i)
  have hi : Function.Injective (fun i => (⟨p i, hp i⟩ : S)) := by
    intro i j he
    have e : p i = p j := congrArg Subtype.val he
    by_contra ne
    exact Set.disjoint_left.mp (P.disjoint ne) (hit i) (e.symm ▸ hit j)
  exact (Fintype.card_le_of_injective _ hi).trans_eq (by rw [Fintype.card_coe, hc])

theorem grid_le_closedNumber (d : ℕ) {m : ℕ} (h : (m : ℝ) < L) :
    m ^ d ≤ closedNumber d L := by
  simpa using packing_le_closedNumber (integerGrid d m) (Nat.cast_nonneg _) h

theorem grid_le_interiorNumber (d m : ℕ) : m ^ d ≤ interiorNumber d m := by
  simpa using packing_le_interiorNumber (integerGrid d m)

end SquarePacking.Piercing
