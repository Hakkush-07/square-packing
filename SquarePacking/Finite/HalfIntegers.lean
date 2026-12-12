module

public import SquarePacking.Finite.Rectangles
public import SquarePacking.Finite.Envelope

/-! # The uniform bound on half-integer squares and its sharpness -/

@[expose] public section

namespace SquarePacking.Finite

theorem packingNumber_half_integer (small : SmallBoards) (field : HalfIntegerField)
    {k : ℕ} (hk : 6 ≤ k) :
    packingNumber (k + 1 / 2) (k + 1 / 2) ≤ k ^ 2 + k - 6 := by
  by_cases h : 12 ≤ k
  · simpa only [pow_two, show (k + k + 1) / 2 = k by omega] using
      rectangle_half_integer field h h
  have hi : k ≤ 11 := by omega
  interval_cases k
  · simpa using Nat.le_of_lt_succ small.n37.capacity
  · simpa using Nat.le_of_lt_succ small.n51.capacity
  · simpa using Nat.le_of_lt_succ small.n67.capacity
  · simpa using Nat.le_of_lt_succ small.n85.capacity
  · simpa using Nat.le_of_lt_succ small.n105.capacity
  · simpa using Nat.le_of_lt_succ small.n127.capacity

theorem minimumSide_half_integer (small : SmallBoards) (field : HalfIntegerField)
    {k : ℕ} (hk : 6 ≤ k) : (k : ℝ) + 1 / 2 < minimumSide (k ^ 2 + k - 5) := by
  by_contra! h
  obtain ⟨hs, hp⟩ := minimumSide_le_iff.mp h
  have lo := (nonempty_packing_iff hs hs).mp hp
  have hi := packingNumber_half_integer small field hk
  omega

theorem minimumWaste_half_integer (small : SmallBoards) (field : HalfIntegerField)
    {k : ℕ} (hk : 6 ≤ k) : 25 / 4 ≤ minimumWaste (k + 1 / 2) := by
  have hn := packingNumber_half_integer small field hk
  have hc : (packingNumber (k + 1 / 2) (k + 1 / 2) : ℝ) + 6 ≤ (k : ℝ) ^ 2 + k := by
    exact_mod_cast show packingNumber (k + 1 / 2) (k + 1 / 2) + 6 ≤ k ^ 2 + k by omega
  unfold minimumWaste
  linarith

private theorem grid_le (k : ℕ) : k * k ≤ packingNumber (k + 1 / 2) (k + 1 / 2) := by
  have h : (k : ℝ) ≤ k + 1 / 2 := by linarith
  simpa only [packingNumber_integer_rect] using
    packingNumber_mono (by positivity) (by positivity) h h

/-- Only the first of the isolated boards is required for equality. -/
theorem packingNumber_six_and_half (h : BoardCertificate 37 (6 + 1 / 2)) :
    packingNumber (6 + 1 / 2) (6 + 1 / 2) = 36 := by
  apply le_antisymm (Nat.le_of_lt_succ h.capacity)
  simpa using grid_le 6

theorem minimumWaste_six_and_half (h : BoardCertificate 37 (6 + 1 / 2)) :
    minimumWaste (6 + 1 / 2) = 25 / 4 := by
  rw [minimumWaste, packingNumber_six_and_half h]
  norm_num

/-- The grid alone rules out extending the bound to any smaller index. -/
theorem minimumWaste_half_integer_lt {k : ℕ} (hk : k < 6) :
    minimumWaste (k + 1 / 2) < 25 / 4 := by
  have hn : (k : ℝ) * k ≤ packingNumber (k + 1 / 2) (k + 1 / 2) := by
    exact_mod_cast grid_le k
  unfold minimumWaste
  linarith [show (k : ℝ) < 6 by exact_mod_cast hk]

/-- The exact minimum over all half-integer sides starting at 6.5. -/
theorem isLeast_half_integer (small : SmallBoards) (field : HalfIntegerField) :
    IsLeast {w : ℝ | ∃ k : ℕ, 6 ≤ k ∧ minimumWaste (k + 1 / 2) = w} (25 / 4) := by
  constructor
  · exact ⟨6, le_rfl, by simpa using minimumWaste_six_and_half small.n37⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact minimumWaste_half_integer small field hk

end SquarePacking.Finite
