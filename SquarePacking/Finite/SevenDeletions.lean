module

public import SquarePacking.Finite.SevenDeletions.Requests

/-! # Bounds for the eight seven-deletion counts -/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite

open SevenDeletions

theorem minimumSide_42 (h : seven.OneSided) : 6.875 < minimumSide 42 := by
  have b := Row.strict h (by decide) (by norm_num [Row.side, seven, Int.fract])
  norm_num [Row.side, seven] at b ⊢
  linarith

theorem minimumSide_57 (h : eight.OneSided) : 7.914 < minimumSide 57 := by
  have b := Row.strict h (by decide) (by norm_num [Row.side, eight, Int.fract])
  norm_num [Row.side, eight] at b ⊢
  linarith

theorem minimumSide_74 (h : nine.OneSided) : 8.9465 < minimumSide 74 := by
  have b := Row.strict h (by decide) (by norm_num [Row.side, nine, Int.fract])
  norm_num [Row.side, nine] at b ⊢
  linarith

theorem minimumSide_93 (h : ten.Endpoint) : 9.975 < minimumSide 93 := by
  obtain ⟨F, hf, hm, hc⟩ := h
  have side : ten.side = 9.975 := by norm_num [Row.side, ten]
  have hL : Int.fract ten.side ≠ 0 := by norm_num [Row.side, ten, Int.fract]
  rw [← side]
  by_contra! hle
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp hle
  have bad := (Field.endpoint_bound hf hL hc P).trans hm
  exact (by decide : ten.cost < 93 * ten.target).not_ge (by exact_mod_cast bad)

theorem minimumSide_114 (h : NeighborChecks) : minimumSide 114 = 11 := by
  refine le_antisymm ?_ ?_
  · simpa using (minimumSide_mono (by decide : 114 ≤ 11 ^ 2)).trans_eq (minimumSide_sq 11)
  obtain ⟨F, hm, hc⟩ := h
  by_contra! hlt
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained 114
  obtain ⟨tile, inside, tilt, hd⟩ := exists_tilted P hx hlt
  obtain ⟨C⟩ := hc tile inside tilt hd
  have hbound := C.bound hd
  norm_num [Row.cost, eleven] at hm hbound
  linarith

theorem minimumSide_137 (h : twelve.Covered) : minimumSide 137 = 12 := by
  simpa [twelve] using Row.exact_side h (by decide) (by rfl) (by decide)

theorem minimumSide_162 (h : thirteen.Covered) : minimumSide 162 = 13 := by
  simpa [thirteen] using Row.exact_side h (by decide) (by rfl) (by decide)

theorem minimumSide_189 (h : fourteen.Covered) : minimumSide 189 = 14 := by
  simpa [fourteen] using Row.exact_side h (by decide) (by rfl) (by decide)

theorem minimumSide_seven_deletions (h : ExactChecks) {k : ℕ} (lo : 11 ≤ k) (hi : k ≤ 14) :
    minimumSide (k ^ 2 - 7) = k := by
  interval_cases k
  · simpa using minimumSide_114 h.side11
  · simpa using minimumSide_137 h.side12
  · simpa using minimumSide_162 h.side13
  · simpa using minimumSide_189 h.side14

/-- Combine the marked board and the three direct line certificates. -/
theorem exactChecks_of_lines {a b c d : Lines}
    (ha : a.cost ≤ eleven.cost) (table : Table a)
    (hb : b.Positive twelve) (hc : c.Positive thirteen) (hd : d.Positive fourteen) :
    ExactChecks :=
  ⟨table.checks ha, b.covered hb, c.covered hc, d.covered hd⟩

/-- The local certificates cover 11–14. The other inputs are de Winter's
four cases at 15–18 and Vachharajani's theorem from 19 onward. -/
theorem minimumSide_seven_deletions_of_eleven (checks : ExactChecks)
    (middle : ∀ k : ℕ, 15 ≤ k → k ≤ 18 → minimumSide (k ^ 2 - 7) = k)
    (large : ∀ k : ℕ, 19 ≤ k → minimumSide (k ^ 2 - 7) = k)
    {k : ℕ} (hk : 11 ≤ k) : minimumSide (k ^ 2 - 7) = k := by
  by_cases small : k ≤ 14
  · exact minimumSide_seven_deletions checks hk small
  by_cases mid : k ≤ 18
  · exact middle k (by omega) mid
  exact large k (by omega)

end SquarePacking.Finite
