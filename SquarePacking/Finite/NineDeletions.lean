module

public import SquarePacking.Finite.NineDeletions.Transfer

/-! # Nine deletions from a square grid

The eight geometric replays cover sides 17 through 23 and side 25.
Two transfers of the side-25 measure supply sides 24 and 26.
The result from side 27 onwards is a separate cited input.
-/

@[expose] public section

namespace SquarePacking.Finite
namespace NineDeletions

/-- Line numerator in twentieths of a density unit, point and threshold
numerators in units of 1/(2^26 times the density denominator). -/
structure Budget where
  line : ℕ
  points : ℕ
  need : ℕ

def Budget.cost (b : Budget) := 2 ^ 26 * b.line + 20 * b.points

def Budget.target (b : Budget) := 20 * b.need

/-- The replay and the Lean export both check these integers against
the same file in verification/external/nine-deletions. -/
def budget : ℕ → Budget
  | 17 => ⟨93927964832, 37990912435720, 1125832395325440⟩
  | 18 => ⟨105645450152, 44082275422472, 1125629726556160⟩
  | 19 => ⟨118010563856, 130851793663028, 1125314449113088⟩
  | 20 => ⟨262178325320, 91789556187112, 2250403747987456⟩
  | 21 => ⟨144756027760, 70470902862372, 1124999238778880⟩
  | 22 => ⟨159198672288, 181024035975193, 1124999238778880⟩
  | 23 => ⟨174258282544, 213468628453329, 1124999238778880⟩
  | 24 => ⟨189919641560, 266115380107717, 1124999238778880⟩
  | 25 => ⟨206379633520, 267382016260812, 1124999238778880⟩
  | 26 => ⟨223519943240, 276789612141425, 1124999238778880⟩
  | _ => ⟨0, 0, 0⟩

theorem strict_cost {k : ℕ} (lo : 17 ≤ k) (hi : k ≤ 26) :
    (budget k).cost < (k ^ 2 - 9) * (budget k).target := by
  interval_cases k <;> decide

/-- The geometric checks on sides 22 and 23 can skip the inherited corners.
The two neighbours of side 25 only need finite comparisons of rows. -/
structure Replay (F : ℕ → Rows) : Prop where
  total : ∀ k, 17 ≤ k → k ≤ 26 → mass (F k) = (budget k).cost
  direct : ∀ k, k ∈ [17, 18, 19, 20, 21, 25] → Covers (F k) k (budget k).target
  outside : ∀ k, k ∈ [22, 23] → Outside (F k) k (budget k).target (19 / 2)
  corner : ∀ k, k ∈ [22, 23] → ∀ i j, Copies (F (k-1)) (F k) (19 / 2) k i j
  images : ∀ k, k ∈ [24, 26] → ∀ i j, Copies (F 25) (F k) (k / 2 + 3 / 4 : ℝ) k i j

variable {F : ℕ → Rows} {k : ℕ}

theorem Replay.covers (h : Replay F) (lo : 17 ≤ k) (hi : k ≤ 26) :
    Covers (F k) k (budget k).target := by
  have h22 : Covers (F 22) 22 (budget 22).target :=
    extend (h.direct 21 (by decide)) (by norm_num)
      (h.corner 22 (by decide)) (h.outside 22 (by decide))
  by_cases direct : k ∈ [17, 18, 19, 20, 21, 25]
  · exact h.direct k direct
  simp only [List.mem_cons, List.not_mem_nil, or_false] at direct
  obtain rfl | rfl | rfl | rfl : k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 26 := by omega
  · exact h22
  · exact extend h22 (by norm_num) (h.corner 23 (by decide)) (h.outside 23 (by decide))
  · exact transfer (h.direct 25 (by decide)) le_rfl (by norm_num) (h.images 24 (by decide))
  · exact transfer (h.direct 25 (by decide)) le_rfl (by norm_num) (h.images 26 (by decide))

theorem Replay.exact (h : Replay F) (lo : 17 ≤ k) (hi : k ≤ 26) :
    minimumSide (k ^ 2 - 9) = k :=
  exact_side (h.covers lo hi) ((h.total k lo hi).trans_lt (strict_cost lo hi)) (Nat.sub_le ..)

end NineDeletions

open NineDeletions

variable {F : ℕ → Rows} (replay : Replay F)
  (large : ∀ k : ℕ, 27 ≤ k → minimumSide (k ^ 2 - 9) = k)

include replay large

theorem minimumSide_nine_deletions {k : ℕ} (hk : 17 ≤ k) :
    minimumSide (k ^ 2 - 9) = k := by
  rcases lt_or_ge k 27 with h | h
  · exact replay.exact hk (by omega)
  · exact large k h

theorem minimumSide_nine_deletions_interval {k n : ℕ} (hk : 17 ≤ k)
    (lo : k ^ 2 - 9 ≤ n) (hi : n ≤ k ^ 2) : minimumSide n = k :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_sq k))
    ((minimumSide_nine_deletions replay large hk).symm.trans_le (minimumSide_mono lo))

end SquarePacking.Finite
