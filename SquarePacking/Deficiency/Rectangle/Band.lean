module

public import SquarePacking.Deficiency.Rectangle.Padding
public import SquarePacking.Deficiency.Rectangle.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining the right band of Hosono's frame

The input is the packing and the estimate for one end in §§3, 9 and 10
of Hosono's draft b4ed315. The deduction below uses no top band. The
area comparison with the full integer rectangle already accounts for
the unoccupied strip above the right band.
-/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.Deficiency.Rectangle

namespace Band

/-- Shortening in §3 for the half-angle tangent t = 1/p + 1/p³. -/
def shortening (p : ℕ) : ℝ :=
  let t := 1 / (p : ℝ) + 1 / (p : ℝ) ^ 3
  2 * t * (p * t - 1) / (1 + t ^ 2)

theorem shortening_bounds {p : ℕ} (hp : 2 < p) :
    0 < shortening p ∧ shortening p < p := by
  have big : (2 : ℝ) < p := by exact_mod_cast hp
  have pos : (0 : ℝ) < p := by linarith
  let t := 1 / (p : ℝ) + 1 / (p : ℝ) ^ 3
  have eq : (p : ℝ) * t - 1 = 1 / (p : ℝ) ^ 2 := by
    unfold t
    field_simp
    ring
  change 0 < 2 * t * (p * t - 1) / (1 + t ^ 2) ∧
    2 * t * (p * t - 1) / (1 + t ^ 2) < p
  rw [eq]
  have ht : 0 < t := by unfold t; positivity
  refine ⟨by positivity, lt_of_le_of_lt ?_ (show (1 : ℝ) < p by linarith)⟩
  rw [div_le_iff₀ (by positivity), one_mul]
  have h : 1 / (p : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by linarith)
  exact (mul_le_of_le_one_right (by positivity) h).trans (by nlinarith [sq_nonneg (t - 1)])

/-- Fill the remaining width by an upright grid of full height. With n = p
this grid is empty. The shortened band keeps all its original tiles. -/
theorem extend {n p k count : ℕ} (hp : 2 < p) (hn : p ≤ n)
    (P : Packing (Fin count) ((p : ℝ) - shortening p) ((k : ℝ) - shortening p)) :
    Nonempty (Packing (Fin ((n - p) * k + count)) ((n : ℝ) - shortening p) k) := by
  obtain ⟨pos, small⟩ := shortening_bounds hp
  let Q := (integerGrid (n - p) k).appendRight (P.enlarge le_rfl (sub_le_self _ pos.le))
    (Nat.cast_nonneg _) (sub_nonneg.mpr small.le)
  have eq : ((n - p : ℕ) : ℝ) + ((p : ℝ) - shortening p) = (n : ℝ) - shortening p := by
    rw [Nat.cast_sub hn]
    ring
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, eq] using
    (show Nonempty (Packing (Fin (Fintype.card ((Fin (n - p) × Fin k) ⊕ Fin count)))
      (((n - p : ℕ) : ℝ) + ((p : ℝ) - shortening p)) k) from
      ⟨Q.reindex (Fintype.equivFin _).symm⟩)

/-- Each end holds N tiles and the center has k − 2j rows of p tiles. -/
theorem loss {n p k j : ℕ} (hn : p ≤ n) (hj : 2 * j ≤ k) (N : ℕ) :
    (n : ℝ) * k - (((n - p) * k + (p * (k - 2 * j) + 2 * N) : ℕ) : ℝ) =
      2 * ((j : ℝ) * p - N) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub hj, Nat.cast_ofNat]
  ring

theorem horizontal_le {n p k j N : ℕ} (hp : 2 < p) (hn : p ≤ n) (hj : 2 * j ≤ k)
    (P : Packing (Fin (p * (k - 2 * j) + 2 * N)) ((p : ℝ) - shortening p)
      ((k : ℝ) - shortening p)) :
    (horizontalDeficiency n k : ℝ) ≤ 2 * ((j : ℝ) * p - N) := by
  obtain ⟨Q⟩ := extend hp hn P
  have h := Q.card_le_compressedPackingNumber (by omega : 0 < n)
    (sub_lt_self _ (shortening_bounds hp).1) (le_refl (k : ℝ))
  rw [Fintype.card_fin] at h
  rw [horizontalDeficiency_real, ← loss hn hj N]
  exact sub_le_sub_left (Nat.cast_le.mpr h) _

end Band

open Band

/-- Cited input from Hosono, §§3 and 9–10. In the source's notation
p = b, j = m and N is the count of one end. The estimate is taken
before summing over ends. No optimal deletion cost occurs in this input. -/
def HosonoBand : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    let p := width k
    let h := scale k
    ∃ j N : ℕ, 2 * j < k ∧
      Nonempty (Packing (Fin (p * (k - 2 * j) + 2 * N)) ((p : ℝ) - shortening p)
        ((k : ℝ) - shortening p)) ∧
      (j : ℝ) * p - N ≤ (k : ℝ) / p + 2 * p / h ^ 2 + 4 * h ^ 3 + C * h ^ (14 / 5 : ℝ)

end SquarePacking.Deficiency.Rectangle
