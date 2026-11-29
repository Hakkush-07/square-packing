module

public import SquarePacking.CubePacking.Basic
import Mathlib.Data.Nat.Find

/-! # Minimum side length and the deletion threshold for cubes -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking

def feasibleSides (n : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ Nonempty (Packing (Fin n) x)}

/-- The infimum of the side lengths that admit a packing of `n` unit cubes. -/
def minimumSide (n : ℕ) : ℝ := sInf (feasibleSides n)

theorem integer_mem_feasibleSides {n k : ℕ} (h : n ≤ k ^ 3) :
    (k : ℝ) ∈ feasibleSides n := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ (Fin 3 → Fin k)) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h)
  exact ⟨Nat.cast_nonneg _, ⟨(integerGrid k).ofEmbedding e⟩⟩

private theorem feasibleSides_nonempty (n : ℕ) : (feasibleSides n).Nonempty := by
  refine ⟨n, integer_mem_feasibleSides ?_⟩
  simpa using Nat.le_pow (a := n) (by decide : 0 < 3)

private theorem feasibleSides_bddBelow (n : ℕ) : BddBelow (feasibleSides n) :=
  ⟨0, fun _ hx => hx.1⟩

theorem minimumSide_lt_iff {n : ℕ} {k : ℝ} :
    minimumSide n < k ↔ ∃ x ∈ feasibleSides n, x < k :=
  csInf_lt_iff (feasibleSides_bddBelow n) (feasibleSides_nonempty n)

theorem minimumSide_mono : Monotone minimumSide := by
  intro n m h
  apply le_csInf (feasibleSides_nonempty m)
  rintro x ⟨hx, ⟨P⟩⟩
  exact csInf_le (feasibleSides_bddBelow n) ⟨hx, ⟨P.ofEmbedding (Fin.castLEEmb h)⟩⟩

@[simp] theorem minimumSide_cube (k : ℕ) : minimumSide (k ^ 3) = k := by
  refine le_antisymm (csInf_le (feasibleSides_bddBelow _) (integer_mem_feasibleSides le_rfl)) ?_
  apply le_csInf (feasibleSides_nonempty _)
  rintro x ⟨hx, ⟨P⟩⟩
  by_contra! h
  have hv := P.card_le_volume hx
  simp only [Fintype.card_fin, Nat.cast_pow] at hv
  exact (pow_lt_pow_left₀ h hx (by decide : 3 ≠ 0)).not_ge hv

@[simp] theorem minimumSide_zero : minimumSide 0 = 0 := by simpa using minimumSide_cube 0

/-- Largest number of unit cubes that fit strictly below the integer side length. -/
def strictPackingNumber (k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => minimumSide n < k) (k ^ 3)

theorem strictPackingNumber_le_cube (k : ℕ) : strictPackingNumber k ≤ k ^ 3 :=
  Nat.findGreatest_le _

theorem minimumSide_strictPackingNumber {k : ℕ} (hk : 0 < k) :
    minimumSide (strictPackingNumber k) < k :=
  Nat.findGreatest_spec (P := fun n => minimumSide n < k) (Nat.zero_le _) (by simpa using hk)

theorem minimumSide_eq_integer_iff {n k : ℕ} (hk : 0 < k) (hn : n ≤ k ^ 3) :
    minimumSide n = k ↔ strictPackingNumber k < n := by
  have hle := (minimumSide_mono hn).trans_eq (minimumSide_cube k)
  constructor
  · intro he
    by_contra! h
    exact ((minimumSide_mono h).trans_lt (minimumSide_strictPackingNumber hk)).ne he
  · intro h
    apply le_antisymm hle
    by_contra! hlt
    exact h.not_ge (Nat.le_findGreatest (P := fun n => minimumSide n < k) hn hlt)

/-- Minimum number of deletions that permits a strict compression, for positive `k`. -/
def packingDeficiency (k : ℕ) : ℕ := k ^ 3 - strictPackingNumber k

/-- Largest number of deletions for which the remaining cubes still require side `k`.
The characterization by minimum side is `le_cStar_iff`. -/
def cStar (k : ℕ) : ℕ := packingDeficiency k - 1

theorem packingDeficiency_eq_cStar_add_one {k : ℕ} (hk : 0 < k) :
    packingDeficiency k = cStar k + 1 := by
  have h := (minimumSide_eq_integer_iff hk le_rfl).mp (minimumSide_cube k)
  unfold cStar packingDeficiency
  omega

theorem le_cStar_iff {k c : ℕ} (hk : 0 < k) (hc : c ≤ k ^ 3) :
    c ≤ cStar k ↔ minimumSide (k ^ 3 - c) = k := by
  rw [minimumSide_eq_integer_iff hk (Nat.sub_le ..)]
  have h := packingDeficiency_eq_cStar_add_one hk
  unfold packingDeficiency at h
  omega

end SquarePacking.CubePacking
