module

public import SquarePacking.Deficiency.Steps.Intervals

/-! # Twelve steps and the one-deletion envelope

The two geometric inputs are uniform inequalities over the reals. Each
interval bound uses one rational packing. The linear bound also uses the
side-22 packing from the grid table. See verification/external/steps.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase


/-- Running minimum of D(i) + k - i, for 1 ≤ i ≤ k.
The auxiliary value at zero gives the correct first value since D(1) = 1. -/
def envelope : ℕ → ℕ
  | 0 => 0
  | k + 1 => min (packingDeficiency (k + 1)) (envelope k + 1)

theorem reaches {k : ℕ} (hk : 1 ≤ k) :
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ envelope k + i = packingDeficiency i + k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [envelope]
    by_cases h : packingDeficiency (k + 1) ≤ envelope k + 1
    · rw [min_eq_left h]
      exact ⟨k + 1, by omega, le_rfl, rfl⟩
    have pos : 1 ≤ k := by
      by_contra! a
      have eq : k = 0 := by omega
      simp [eq, envelope, one] at h
    obtain ⟨i, hi, le, eq⟩ := ih pos
    exact ⟨i, hi, by omega, by omega⟩

theorem competitor {k i : ℕ} (hi : 1 ≤ i) (le : i ≤ k) :
    envelope k + i ≤ packingDeficiency i + k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [envelope]
    by_cases eq : i = k + 1
    · subst i
      omega
    have := ih (by omega)
    omega

variable (ct : CornerTest) (bt : ChainTest)
include ct bt

theorem gap {k : ℕ} (hk : 1 ≤ k) :
    envelope k ≤ packingDeficiency k ∧ packingDeficiency k ≤ envelope k + 1 := by
  have low := competitor hk le_rfl
  obtain ⟨i, hi, le, eq⟩ := reaches hk
  have high := extend ct bt hi (k - i)
  rw [show i + (k - i) = k by omega] at high
  omega

omit bt in
theorem sharp : packingDeficiency 2 = envelope 2 + 1 ∧ cStar 2 = cStar 1 + 2 := by
  have eq := two ct
  have a := packingDeficiency_eq_cStar_add_one (k := 1) (by decide)
  have b := packingDeficiency_eq_cStar_add_one (k := 2) (by decide)
  have h : envelope 2 = 2 := by norm_num [envelope, one, eq]
  have := one
  omega

theorem steps {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    cStar (k + r) ≤ cStar k + envelope (r + 1) := by
  obtain ⟨t, ht, le, eq⟩ := reaches (show 1 ≤ r + 1 by omega)
  have h := interval ct bt hk hr ht le
  rw [packingDeficiency_eq_cStar_add_one (by omega),
    packingDeficiency_eq_cStar_add_one hk] at h
  omega

theorem general {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    cStar (k + r) ≤ cStar k + r + 1 := by
  have h := steps ct bt hk hr
  have c := competitor (k := r + 1) (le_refl 1) (by omega)
  rw [one] at c
  omega

private theorem witness {k r t n a : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (le : t ≤ r + 1) (fit : n ≤ strictPackingNumber t)
    (saving : t ^ 2 - n + a + 1 ≤ t) : cStar (k + r) + a ≤ cStar k + r := by
  have h := steps ct bt hk hr
  have c := competitor ht le
  unfold packingDeficiency at c
  omega

theorem twelve (fit : 157 ≤ strictPackingNumber 13) {k r : ℕ} (hk : 1 ≤ k) (hr : 12 ≤ r) :
    cStar (k + r) ≤ cStar k + r :=
  witness ct bt (a := 0) hk (by omega) (by decide) (by omega) fit (by decide)

theorem seventeen (fit : 308 ≤ strictPackingNumber 18) {k r : ℕ} (hk : 1 ≤ k) (hr : 17 ≤ r) :
    cStar (k + r) + 1 ≤ cStar k + r :=
  witness ct bt hk (by omega) (by decide) (by omega) fit (by decide)

theorem twenty (fit : 423 ≤ strictPackingNumber 21) {k r : ℕ} (hk : 1 ≤ k) (hr : 20 ≤ r) :
    cStar (k + r) + 2 ≤ cStar k + r :=
  witness ct bt hk (by omega) (by decide) (by omega) fit (by decide)

/-- The side-23 packing gives an increase of at most 19 over 22 steps.
The overlap case allows the starting length 22. -/
theorem twenty_two (fit : 510 ≤ strictPackingNumber 23) {k r : ℕ} (hk : 1 ≤ k) (hr : 22 ≤ r) :
    cStar (k + r) + 3 ≤ cStar k + r :=
  witness ct bt hk (by omega) (by decide) (by omega) fit (by decide)

/-- Starting at side one gives the linear bound from 23 onwards.
The two smaller boards are covered by their own strict packings. -/
theorem linear_from_twenty_one (fit21 : 423 ≤ strictPackingNumber 21)
    (fit22 : 465 ≤ strictPackingNumber 22) (fit23 : 510 ≤ strictPackingNumber 23)
    {k : ℕ} (hk : 21 ≤ k) : cStar k + 4 ≤ k := by
  by_cases large : 23 ≤ k
  · have bound := twenty_two ct bt fit23 (k := 1) (r := k - 1) le_rfl (by omega)
    rw [Nat.add_sub_of_le (by omega : 1 ≤ k)] at bound
    have zero := packingDeficiency_eq_cStar_add_one (k := 1) (by decide)
    rw [one] at zero
    omega
  have d := packingDeficiency_eq_cStar_add_one (k := k) (by omega)
  rcases (show k = 21 ∨ k = 22 by omega) with rfl | rfl <;>
    norm_num [packingDeficiency] at d <;> omega

theorem nonincrease (fit : 308 ≤ strictPackingNumber 18) {k : ℕ} (hk : 1 ≤ k) :
    ∃ i, k ≤ i ∧ i < k + 17 ∧ cStar (i + 1) ≤ cStar i := by
  by_contra! all
  have rise (n : ℕ) (le : n ≤ 17) : cStar k + n ≤ cStar (k + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a := ih (by omega)
      have b := all (k + n) (by omega) (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt a b)
  have h := seventeen ct bt fit hk (le_refl 17)
  have f := rise 17 le_rfl
  omega

/-- Two indices on the same level of D(i) - i lie within sixteen steps.
The additive form avoids truncated subtraction. -/
theorem level_span (fit : 308 ≤ strictPackingNumber 18) {i j : ℕ} (hi : 1 ≤ i) (le : i ≤ j)
    (same : packingDeficiency i + j = packingDeficiency j + i) : j ≤ i + 16 := by
  by_contra! h
  have strict := seventeen ct bt fit (r := j - i) hi (by omega)
  rw [Nat.add_sub_of_le le] at strict
  rw [packingDeficiency_eq_cStar_add_one hi,
    packingDeficiency_eq_cStar_add_one (hi.trans le)] at same
  omega

end SquarePacking.Deficiency.Steps
