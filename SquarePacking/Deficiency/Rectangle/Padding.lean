module

public import SquarePacking.Deficiency.Rectangle.Basic

/-! # Appending columns to a compressed rectangle

Place an upright grid next to a narrower packing. The grid adds exactly as
many tiles as the increase in the integer target area, preserving the loss.
-/

@[expose] public section
noncomputable section

namespace SquarePacking

/-- Put two packings of the same height side by side. They may touch along
the common vertical edge. -/
def Packing.appendRight {ι κ : Type*} {x y b : ℝ} (P : Packing ι x b) (Q : Packing κ y b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Packing (ι ⊕ κ) (x + y) b where
  tile := Sum.elim P.tile (fun j => (Q.tile j).translate (x, 0))
  contained := by
    rintro (i | j)
    · exact (P.enlarge (le_add_of_nonneg_right hy) le_rfl).contained i
    · intro p hp
      have h := Q.contained j ((UnitSquare.mem_closedTile_translate _ (x, 0) p).mp hp)
      change (0 ≤ p.1 - x ∧ p.1 - x ≤ y) ∧ p.2 - 0 ∈ Set.Icc 0 b at h
      rw [sub_zero] at h
      exact ⟨⟨hx.trans (sub_nonneg.mp h.1.1), by linarith [h.1.2]⟩, h.2⟩
  disjoint := by
    apply P.disjoint_with_exterior
    · intro j
      apply Set.disjoint_left.mpr
      intro p hp hp'
      have h := Q.openTile_subset j ((UnitSquare.mem_openTile_translate _ (x, 0) p).mp hp)
      exact (not_lt.mpr hp'.1.2) (sub_pos.mp (show 0 < p.1 - x from h.1.1))
    · intro i j hij
      exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp (Q.disjoint hij)
        ((UnitSquare.mem_openTile_translate _ (x, 0) p).mp hp)
        ((UnitSquare.mem_openTile_translate _ (x, 0) p).mp hq)

variable {a b w : ℕ}

/-- Add any number of complete columns to a witness of strict compression. -/
theorem compressedPackingNumber_add (ha : 0 < a) (b t : ℕ) :
    compressedPackingNumber a b + t * b ≤ compressedPackingNumber (a + t) b := by
  obtain ⟨x, hx, hxa, ⟨P⟩⟩ := (le_compressedPackingNumber_iff (b := b) ha).mp le_rfl
  let Q := P.appendRight (integerGrid t b) hx.le (Nat.cast_nonneg _)
  have ht : x + t < ((a + t : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    exact add_lt_add_left hxa _
  simpa using Q.card_le_compressedPackingNumber (Nat.add_pos_left ha t) ht (le_refl (b : ℝ))

theorem horizontalDeficiency_add_le (ha : 0 < a) (b t : ℕ) :
    horizontalDeficiency (a + t) b ≤ horizontalDeficiency a b := by
  have h := compressedPackingNumber_add ha b t
  rw [horizontalDeficiency, horizontalDeficiency, Nat.add_mul]
  omega

theorem horizontalDeficiency_succ_le (ha : 0 < a) (b : ℕ) :
    horizontalDeficiency (a + 1) b ≤ horizontalDeficiency a b :=
  horizontalDeficiency_add_le ha b 1

/-- For a fixed height, increasing the positive integer width can only help. -/
theorem horizontalDeficiency_antitone (ha : 0 < a) (haw : a ≤ w) (b : ℕ) :
    horizontalDeficiency w b ≤ horizontalDeficiency a b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le haw
  exact horizontalDeficiency_add_le ha b t

theorem horizontalDeficiency_le_diagonal (hb : 0 < b) (h : b ≤ a) :
    horizontalDeficiency a b ≤ horizontalDeficiency b b :=
  horizontalDeficiency_antitone hb h b

theorem diagonal_le_horizontalDeficiency (hb : 0 < b) (h : b ≤ a) :
    horizontalDeficiency a a ≤ horizontalDeficiency b a :=
  horizontalDeficiency_antitone hb h a

theorem rectangleDeficiency_le_diagonal (ha : 0 < a) (hb : 0 < b) :
    rectangleDeficiency a b ≤ horizontalDeficiency (min a b) (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact (min_le_right ..).trans (horizontalDeficiency_le_diagonal ha h)
  · rw [min_eq_right h]
    exact (min_le_left ..).trans (horizontalDeficiency_le_diagonal hb h)

theorem rectangleDeficiency_le_packingDeficiency (ha : 0 < a) (hb : 0 < b) :
    rectangleDeficiency a b ≤ packingDeficiency (min a b) :=
  (rectangleDeficiency_le_diagonal ha hb).trans
    (horizontalDeficiency_le_packingDeficiency (lt_min ha hb))

@[simp] theorem horizontalDeficiency_one_right (ha : 0 < a) :
    horizontalDeficiency a 1 = 1 := by
  have upper := horizontalDeficiency_le_diagonal one_pos ha
  rw [horizontalDeficiency_one_left] at upper
  exact le_antisymm upper (horizontalDeficiency_pos ha one_pos)

@[simp] theorem rectangleDeficiency_one_right (ha : 0 < a) :
    rectangleDeficiency a 1 = 1 := by
  rw [rectangleDeficiency, horizontalDeficiency_one_right ha, horizontalDeficiency_one_left,
    min_eq_left ha]

@[simp] theorem rectangleDeficiency_one_left (hb : 0 < b) :
    rectangleDeficiency 1 b = 1 := by
  rw [rectangleDeficiency_comm, rectangleDeficiency_one_right hb]

@[simp] theorem cStarRect_one_right (a : ℕ) : cStarRect a 1 = 0 := by
  cases a with
  | zero => simp [cStarRect, rectangleDeficiency, horizontalDeficiency]
  | succ a => simp [cStarRect]

@[simp] theorem cStarRect_one_left (b : ℕ) : cStarRect 1 b = 0 := by
  rw [cStarRect_comm, cStarRect_one_right]

end SquarePacking
