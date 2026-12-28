module

public import SquarePacking.Finite.Interpolation
public import SquarePacking.Finite.FiveUnits.Rows
import Mathlib.Tactic.Linarith

/-! # Five units above the area bound

The geometry is an explicit input. The finite sweep can use interpolation
or deletion bounds directly, or select one of the two perimeter tests.
Above the uniform cutoff it is enough to check three fixed signed rows.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.FiveUnits

/-- Reduction of a packing with waste at most five to the normalized
flux and layer estimates in the paper. -/
def Reduction (k m : ℕ) : Prop :=
  ∀ L : ℝ, Packing (Fin (k ^ 2 + m)) L L → k < L → L < k + 1 →
    L ^ 2 ≤ (k : ℝ) ^ 2 + m + 5 → Estimates k m (L - k)

/-- In the finite range the applicable row can be selected using k and m
alone. Any packing passing that selection must waste strictly more than
five units if it fits below the next grid. -/
theorem strict {k m : ℕ} (hm : 1 ≤ m) (geom : Reduction k m)
    (pick : (0 < k ∧ Selected k m) ∨ (610 ≤ k ∧ UniformChecks))
    {L : ℝ} (p : Packing (Fin (k ^ 2 + m)) L L) (hl : 0 ≤ L) (hu : L < k + 1) :
    (k : ℝ) ^ 2 + m + 5 < L ^ 2 := by
  have card : (k : ℝ) ^ 2 + m ≤ L ^ 2 := by
    simpa only [sq, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] using p.card_le_area hl hl
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have lo : (k : ℝ) < L := by
    by_contra! h
    linarith only [card, hm', pow_le_pow_left₀ hl h 2]
  by_contra! area
  have h := geom L p lo hu area
  have bound : ((k : ℝ) + (L - k)) ^ 2 ≤ (k : ℝ) ^ 2 + m + 5 := by
    rw [show (k : ℝ) + (L - k) = L by ring]
    exact area
  rcases pick with ⟨hk, trial⟩ | ⟨hk, tests⟩
  · exact finite_exclusion h (by exact_mod_cast hk) bound trial
  · exact uniform_exclusion h tests (by exact_mod_cast hk) hm'
      (by exact_mod_cast (show m = 1 ∨ 2 ≤ m by omega))
      (by exact_mod_cast (show m ≤ 4 ∨ 5 ≤ m by omega)) bound

theorem area {k m : ℕ} (hm : 1 ≤ m) (geom : Reduction k m)
    (pick : (0 < k ∧ Selected k m) ∨ (610 ≤ k ∧ UniformChecks)) :
    min (((k : ℝ) + 1) ^ 2) ((k : ℝ) ^ 2 + m + 5) ≤ minimumSide (k ^ 2 + m) ^ 2 := by
  obtain ⟨hl, ⟨p⟩⟩ := minimumSide_attained (k ^ 2 + m)
  rcases lt_or_ge (minimumSide (k ^ 2 + m)) ((k : ℝ) + 1) with hu | hu
  · exact min_le_of_right_le (strict hm geom pick p hl hu).le
  · exact min_le_of_left_le (pow_le_pow_left₀ (by positivity) hu 2)

/-- No interpolation, table of finite counts or asymptotic threshold is
needed for the all-offset result. -/
theorem uniform {k m : ℕ} (hk : 610 ≤ k) (hm : 1 ≤ m)
    (geom : Reduction k m) (checks : UniformChecks) :
    min (((k : ℝ) + 1) ^ 2) ((k : ℝ) ^ 2 + m + 5) ≤ minimumSide (k ^ 2 + m) ^ 2 :=
  area hm geom (.inr ⟨hk, checks⟩)

/-- Sufficient conditions on the offset, including the short initial range
where interpolation already works from one third of the grid side. -/
def Range (k m : ℕ) : Prop :=
  124 ≤ m ∨ 123 * k < 266 * m ∨ (k ≤ 146 ∧ k ≤ 3 * m) ∨
  (300 ≤ k ∧ 52 ≤ m) ∨ (350 ≤ k ∧ 10 ≤ m) ∨ (400 ≤ k ∧ 5 ≤ m) ∨
  (420 ≤ k ∧ 4 ≤ m) ∨ (450 ≤ k ∧ 3 ≤ m) ∨ (500 ≤ k ∧ 2 ≤ m) ∨ 610 ≤ k

/-- For each count the finite computation selects a perimeter test, a
profile with an admissible trial, or one of the two near-grid bounds. -/
def Certificate (k m : ℕ) : Prop :=
  let n := k ^ 2 + m
  let K := k + 1
  Selected k m ∨
    (∃ (b : Interpolation.Board) (t : ℝ), Nonempty b.Geometry ∧ b.Wide ∧
      0 < t ∧ t ≤ 0.04 ∧ b.price t + 5 ≤ b.side t ^ 2 ∧
      b.u - b.price t ≤ 2 * b.side t * (b.L - b.side t) ∧
      b.price t < n ∧ (n : ℝ) + 5 ≤ b.L ^ 2) ∨
    (K ^ 2 - 8 ≤ n ∧ minimumSide (K ^ 2 - 8) = K) ∨
    (let d := K ^ 2 - n
     let σ : ℝ := 2197817169088645079 / 312500000000000000
     let z := (K : ℝ) - (d - σ) / (2 * (K - 14 : ℝ))
     32 ≤ K ∧ 9 ≤ d ∧ d ≤ 7 + (K - 14) / 6 ∧
       0 < z ∧ z < minimumSide n ∧ (n : ℝ) + 5 ≤ z ^ 2)

/-- Combine finite certificates and the three fixed signed tests. Only
the cases below 610 use the enumeration. -/
theorem correction {k m : ℕ} (hk : 21 ≤ k) (hm : 1 ≤ m) (hi : m ≤ 2 * k)
    (range : Range k m) (geom : Reduction k m) (checks : UniformChecks)
    (finite : ∀ i j : ℕ, 21 ≤ i → i < 610 → 1 ≤ j → j ≤ 2 * i → Range i j →
      Certificate i j) :
    min (((k : ℝ) + 1) ^ 2) ((k : ℝ) ^ 2 + m + 5) ≤ minimumSide (k ^ 2 + m) ^ 2 := by
  rcases le_or_gt 610 k with large | small
  · exact uniform large hm geom checks
  rcases finite k m hk small hm hi range with pick |
      ⟨b, t, ⟨h⟩, wide, ht, hτ, ha, slope, lo, high⟩ | ⟨count, grid⟩ | ⟨_, _, _, hz, lower, pay⟩
  · exact area hm geom (.inl ⟨by omega, pick⟩)
  · apply min_le_of_right_le
    simpa only [Nat.cast_add, Nat.cast_pow] using
      Interpolation.Board.area_interval h wide ht hτ ha slope lo high
  · apply min_le_of_left_le
    apply pow_le_pow_left₀ (by positivity)
    simpa using grid.symm.trans_le (minimumSide_mono count)
  · apply min_le_of_right_le
    simpa only [Nat.cast_add, Nat.cast_pow] using pay.trans (pow_le_pow_left₀ hz.le lower.le 2)

/-- At every side in a large row, waste at most five forces grid capacity.
The reverse implication for the side threshold uses only the upright grid. -/
theorem grid_threshold {k : ℕ} {x : ℝ} (hk : 610 ≤ k) (lo : k ≤ x) (hi : x < k + 1)
    (geom : ∀ m : ℕ, 1 ≤ m → Reduction k m) (checks : UniformChecks) :
    (minimumWaste x ≤ 5 ↔ x ≤ Real.sqrt ((k : ℝ) ^ 2 + 5)) ∧
    (minimumWaste x ≤ 5 → packingNumber x x = k ^ 2) := by
  have hx : 0 ≤ x := (Nat.cast_nonneg k).trans lo
  have grid : k ^ 2 ≤ packingNumber x x := by
    simpa [pow_two] using packingNumber_mono hx hx lo lo
  have cap (small : minimumWaste x ≤ 5) : packingNumber x x = k ^ 2 := by
    by_contra ne
    let m := packingNumber x x - k ^ 2
    have hm : 1 ≤ m := by unfold m; omega
    have eq : k ^ 2 + m = packingNumber x x := Nat.add_sub_of_le grid
    have fit : Nonempty (Packing (Fin (k ^ 2 + m)) x x) := by
      rw [eq]
      exact packingNumber_attained x x
    obtain ⟨p⟩ := fit
    have big := strict hm (geom m hm) (.inr ⟨hk, checks⟩) p hx hi
    rw [minimumWaste, ← eq, Nat.cast_add, Nat.cast_pow] at small
    linarith
  refine ⟨?_, cap⟩
  rw [Real.le_sqrt hx (by positivity)]
  constructor
  · intro small
    have eq := cap small
    rw [minimumWaste, eq, Nat.cast_pow] at small
    linarith
  · intro side
    have lower : (k : ℝ) ^ 2 ≤ packingNumber x x := by exact_mod_cast grid
    unfold minimumWaste
    linarith

end SquarePacking.Finite.FiveUnits
