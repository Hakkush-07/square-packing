module

public import SquarePacking.WastedSpace.TailProfiles.Separated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Taking square roots before summing angular bands -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Real

variable {L M A : ℝ} {n : ℕ} {S : Finset ℝ}

def Valid (M s : ℝ) := 0 < s ∧ s ≤ 1 ∧ 1 ≤ M * s ^ 3

def population (P : Packing (Fin n) L L) (s : ℝ) := P.tiltBand (s ^ 2 / 4) (s ^ 2)

/-- The analytic input from the localized diagonal test in the paper.
G pays for the line projections and H for the transport errors. -/
def Localized (A : ℝ) : Prop :=
  ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {M : ℝ}, 0 ≤ L → 1 ≤ M → P.waste ≤ M →
    ∀ S : Finset ℝ, Separated S → (∀ s ∈ S, Valid M s) →
      ∃ G H : ℝ → ℝ, (∑ s ∈ S, (G s + H s)) ≤ A * M ∧
        ∀ s ∈ S, 0 ≤ G s ∧ 0 ≤ H s ∧
          s ^ 3 * population P s ≤ A ^ 2 * (M / s ^ 3 + M ^ 2 * √s + G s * H s)

private theorem first (hm : 1 ≤ M) (sep : Separated S) (ok : ∀ s ∈ S, Valid M s) :
    ∑ s ∈ S, √(M / s ^ 3) ≤ 10 * M := by
  have mp := zero_lt_one.trans_le hm
  apply geometric sep mp.le
  · intro s hs
    obtain ⟨sp, -, h⟩ := ok s hs
    rw [sqrt_le_iff, div_le_iff₀ (by positivity)]
    exact ⟨mp.le, by linarith only [mul_le_mul_of_nonneg_left h mp.le]⟩
  intro x hx y hy h
  have xp := (ok _ hx).1
  have yp := (ok _ hy).1
  right
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) h 3, pow_pos xp 3]

private theorem second (sep : Separated S) (ok : ∀ s ∈ S, Valid M s) :
    ∑ s ∈ S, √√s ≤ 10 * 1 := by
  apply geometric sep zero_le_one
  · intro s hs
    simpa using sqrt_le_sqrt (sqrt_le_sqrt (ok s hs).2.1)
  exact fun x hx _ _ h => Or.inl (fourth_gap (ok _ hx).1.le h)

private theorem root_estimate {s G H N : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (sp : 0 < s) (gp : 0 ≤ G) (hp : 0 ≤ H)
    (le : s ^ 3 * N ≤ A ^ 2 * (M / s ^ 3 + M ^ 2 * √s + G * H)) :
    √(s ^ 3) * √N ≤ A * (√(M / s ^ 3) + M * √√s + (G + H)) := by
  rw [← sqrt_mul (by positivity), sqrt_le_iff, mul_pow]
  refine ⟨by positivity, le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  have sq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by
    linarith only [mul_nonneg hx hy]
  apply le_trans _ (sq _ _ (by positivity) (by positivity))
  apply add_le_add _ (by nlinarith [mul_nonneg gp hp])
  apply le_trans _ (sq _ _ (by positivity) (by positivity))
  rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (sqrt_nonneg _)]

theorem bands (ha : 0 ≤ A) (localize : Localized A)
    (P : Packing (Fin n) L L) (hl : 0 ≤ L) (hm : 1 ≤ M) (hw : P.waste ≤ M)
    (sep : Separated S) (ok : ∀ s ∈ S, Valid M s) :
    ∑ s ∈ S, √(s ^ 3) * √(population P s) ≤ A * (20 + A) * M := by
  obtain ⟨G, H, sum, point⟩ := localize P hl hm hw S sep ok
  have mp := zero_le_one.trans hm
  calc
    _ ≤ ∑ s ∈ S, A * (√(M / s ^ 3) + M * √√s + (G s + H s)) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨gp, hp, h⟩ := point s hs
      exact root_estimate ha mp (ok s hs).1 gp hp h
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, mul_assoc A (20 + A)]
      apply mul_le_mul_of_nonneg_left _ ha
      linarith only [sum, first hm sep ok, mul_le_mul_of_nonneg_left (second sep ok) mp]

end SquarePacking.WastedSpace.TailProfiles
