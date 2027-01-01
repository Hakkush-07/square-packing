module

public import SquarePacking.Deficiency.Compression
public import SquarePacking.Deficiency.StrictRectangle
import SquarePacking.Finite.TileBounds

/-! # Deletions allowing either side of a rectangle to decrease

A successful packing can be enlarged in the unchanged direction. Thus the first
successful deletion count is the smaller of the two width compression costs.
Both sides are allowed to decrease, but only one decrease is required.
-/

@[expose] public section
noncomputable section

namespace SquarePacking

/-- The fewest deletions permitting a decrease of at least one side. -/
def rectangleDeficiency (a b : ℕ) : ℕ :=
  min (horizontalDeficiency a b) (horizontalDeficiency b a)

/-- The last deletion count for which the integer rectangle is optimal. -/
def cStarRect (a b : ℕ) : ℕ := rectangleDeficiency a b - 1

variable {a b c n : ℕ}

theorem rectangleDeficiency_comm (a b : ℕ) :
    rectangleDeficiency a b = rectangleDeficiency b a := min_comm ..

theorem cStarRect_comm (a b : ℕ) : cStarRect a b = cStarRect b a := by
  rw [cStarRect, rectangleDeficiency_comm, cStarRect]

@[simp] theorem rectangleDeficiency_self (k : ℕ) :
    rectangleDeficiency k k = horizontalDeficiency k k := min_self _

theorem horizontalDeficiency_real (a b : ℕ) :
    (horizontalDeficiency a b : ℝ) = (a : ℝ) * b - compressedPackingNumber a b := by
  rw [horizontalDeficiency, Nat.cast_sub (compressedPackingNumber_le a b), Nat.cast_mul]

theorem horizontalDeficiency_pos (ha : 0 < a) (hb : 0 < b) :
    0 < horizontalDeficiency a b := by
  obtain ⟨P, hP⟩ := compressedPackingNumber_attained ha b
  have h : (1 : ℝ) ≤ horizontalDeficiency a b := by
    rw [horizontalDeficiency_real]
    simpa only [Packing.waste, Fintype.card_fin] using P.one_le_waste_of_strictlyCompressed hb hP
  exact Nat.succ_le_iff.mp (by exact_mod_cast h)

theorem rectangleDeficiency_pos (ha : 0 < a) (hb : 0 < b) :
    0 < rectangleDeficiency a b :=
  lt_min (horizontalDeficiency_pos ha hb) (horizontalDeficiency_pos hb ha)

theorem rectangleDeficiency_le_area (a b : ℕ) : rectangleDeficiency a b ≤ a * b :=
  (min_le_left ..).trans (Nat.sub_le _ _)

theorem rectangleDeficiency_eq_cStarRect_add_one (ha : 0 < a) (hb : 0 < b) :
    rectangleDeficiency a b = cStarRect a b + 1 :=
  (Nat.sub_add_cancel (rectangleDeficiency_pos ha hb)).symm

/-- Empty packings can occur even with nonpositive container dimensions. Enlarge the
width to at least half the target so that the witness is always positive. -/
theorem Packing.card_le_compressedPackingNumber {ι : Type*} [Fintype ι] {x y : ℝ}
    (P : Packing ι x y) (ha : 0 < a) (hx : x < a) (hy : y ≤ b) :
    Fintype.card ι ≤ compressedPackingNumber a b := by
  classical
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  let u := max x ((a : ℝ) / 2)
  have hu : 0 < u := (half_pos ha').trans_le (le_max_right ..)
  have hua : u < a := max_lt hx (half_lt_self ha')
  let Q := (P.enlarge (le_max_left x ((a : ℝ) / 2)) hy).reindex (Fintype.equivFin ι).symm
  let R := Q.enlarge hua.le le_rfl
  apply Nat.le_findGreatest (P := fun m => ∃ S : Packing (Fin m) a b, S.StrictlyCompressed)
  · simpa using R.card_le_packingNumber ha'.le (Nat.cast_nonneg b)
  · exact ⟨R, u, hu, hua, Q.contained⟩

theorem le_compressedPackingNumber_iff (ha : 0 < a) :
    n ≤ compressedPackingNumber a b ↔
      ∃ x : ℝ, 0 < x ∧ x < a ∧ Nonempty (Packing (Fin n) x b) := by
  constructor
  · intro h
    obtain ⟨P, x, hx, hxa, htiles⟩ := compressedPackingNumber_attained ha b
    let Q : Packing (Fin (compressedPackingNumber a b)) x b := ⟨P.tile, htiles, P.disjoint⟩
    exact ⟨x, hx, hxa, ⟨Q.firstTiles h⟩⟩
  · rintro ⟨x, -, hx, ⟨P⟩⟩
    simpa using P.card_le_compressedPackingNumber ha hx (le_refl (b : ℝ))

theorem horizontalDeficiency_le_iff (ha : 0 < a) :
    horizontalDeficiency a b ≤ c ↔
      ∃ x : ℝ, 0 < x ∧ x < a ∧ Nonempty (Packing (Fin (a * b - c)) x b) := by
  rw [horizontalDeficiency, tsub_le_iff_tsub_le, le_compressedPackingNumber_iff ha]

theorem Packing.rectangleDeficiency_le {x y : ℝ} (P : Packing (Fin (a * b - c)) x y)
    (ha : 0 < a) (hb : 0 < b) (hx : x ≤ a) (hy : y ≤ b) (h : x < a ∨ y < b) :
    rectangleDeficiency a b ≤ c := by
  rw [rectangleDeficiency, min_le_iff, horizontalDeficiency, horizontalDeficiency,
    Nat.mul_comm b a]
  rcases h with h | h
  · exact Or.inl (tsub_le_iff_tsub_le.mpr (by
      simpa using P.card_le_compressedPackingNumber ha h hy))
  · exact Or.inr (tsub_le_iff_tsub_le.mpr (by
      simpa using P.swapAxes.card_le_compressedPackingNumber hb h hx))

/-- Every successful deletion count admits a witness with positive side lengths,
including deletion of the entire grid. -/
theorem rectangleDeficiency_le_iff (ha : 0 < a) (hb : 0 < b) :
    rectangleDeficiency a b ≤ c ↔
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≤ a ∧ y ≤ b ∧ (x < a ∨ y < b) ∧
        Nonempty (Packing (Fin (a * b - c)) x y) := by
  constructor
  · rw [rectangleDeficiency, min_le_iff, horizontalDeficiency_le_iff ha,
      horizontalDeficiency_le_iff hb, Nat.mul_comm b a]
    rintro (⟨x, hx, hxa, hP⟩ | ⟨y, hy, hyb, ⟨P⟩⟩)
    · exact ⟨x, b, hx, Nat.cast_pos.mpr hb, hxa.le, le_rfl, Or.inl hxa, hP⟩
    · exact ⟨a, y, Nat.cast_pos.mpr ha, hy, le_rfl, hyb.le, Or.inr hyb, ⟨P.swapAxes⟩⟩
  · rintro ⟨x, y, -, -, hx, hy, h, ⟨P⟩⟩
    exact P.rectangleDeficiency_le ha hb hx hy h

/-- With at most this many deletions, neither side can decrease without increasing
the other. The quantification over all real sides also covers the empty packing. -/
theorem le_cStarRect_iff (ha : 0 < a) (hb : 0 < b) :
    c ≤ cStarRect a b ↔ ∀ {x y : ℝ}, Packing (Fin (a * b - c)) x y →
      x ≤ a → y ≤ b → x = a ∧ y = b := by
  rw [← Nat.lt_succ_iff, Nat.succ_eq_add_one, ← rectangleDeficiency_eq_cStarRect_add_one ha hb]
  constructor
  · intro hc x y P hx hy
    have h := mt (P.rectangleDeficiency_le ha hb hx hy) (not_le.mpr hc)
    exact ⟨hx.eq_of_not_lt (fun h' => h (.inl h')), hy.eq_of_not_lt (fun h' => h (.inr h'))⟩
  · intro opt
    by_contra! h
    obtain ⟨x, y, -, -, hx, hy, hs, ⟨P⟩⟩ := (rectangleDeficiency_le_iff ha hb).mp h
    obtain ⟨rfl, rfl⟩ := opt P hx hy
    exact hs.elim (lt_irrefl _) (lt_irrefl _)

/-- A rectangle of width strictly below one cannot contain a unit square. -/
@[simp] theorem horizontalDeficiency_one_left (b : ℕ) : horizontalDeficiency 1 b = b := by
  have h : compressedPackingNumber 1 b = 0 := by
    by_contra! hn
    obtain ⟨P, x, -, hx, htiles⟩ := compressedPackingNumber_attained (by decide : 0 < 1) b
    obtain ⟨lo, hi⟩ := (Finite.center_range (htiles ⟨0, Nat.pos_of_ne_zero hn⟩)).1
    norm_num at hx
    linarith
  simp [horizontalDeficiency, h]

end SquarePacking
