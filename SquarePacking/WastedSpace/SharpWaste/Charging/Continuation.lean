module

public import SquarePacking.WastedSpace.SharpWaste.Charging.RowState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform continuation across a strip

Stop at the first center beyond the requested endpoint. The
total error of both rows is bounded by the increase of the
potential, independently of the distance traveled.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ}

def alternating (p : ℝ) (n : ℕ) := 1 / 2 + (-1 : ℝ) ^ n * (p - 1 / 2)

structure Rows (X Y : ι → ℝ) (f : ℕ → ι) (n : ℕ) (a r t p ρ σ : ℝ) (cost : ℝ → ℝ) : Prop where
  endPoint : r ≤ X (f n)
  before : ∀ m < n, X (f m) < r
  core : ∀ m ≤ n, X (f m) ∈ Icc a (r + 1)
  state : ∀ m ≤ n, RowState X Y (f m) (f (m+1)) t
    (alternating p m) ρ ((-1) ^ m * σ) (cost (X (f m)))
  total : (∑ m ∈ Finset.range n, stepError X Y ((-1) ^ m * σ) (f m) (f (m+1)) (f (m+2))) ≤
    cost (X (f n)) - cost (X (f 0))

variable {a r t p ρ σ B : ℝ} {cost : ℝ → ℝ} {i j : ι}

theorem Strip.continue_rows (D : Strip X Y a r t ρ B cost)
    (start : X i ∈ Icc a (r + 1)) (init : RowState X Y i j t p ρ σ (cost (X i))) :
    ∃ n f, f 0 = i ∧ f 1 = j ∧ Rows X Y f n a r t p ρ σ cost := by
  have pr := D.pos
  obtain ⟨k, fuel⟩ := exists_nat_gt ((r - X i) / (ρ / 2))
  have reach : r ≤ X i + (k : ℝ) * (ρ / 2) := by
    linarith only [(div_lt_iff₀ (half_pos pr)).mp fuel]
  clear fuel
  induction k generalizing i j p σ
  all_goals
    by_cases done : r ≤ X i
    · let f (m : ℕ) := if m = 0 then i else j
      refine ⟨0, f, rfl, rfl, done, by simp, ?_, ?_, by simp⟩
      · intro m hm
        simpa [Nat.eq_zero_of_le_zero hm, f] using start
      intro m hm
      have m0 := Nat.eq_zero_of_le_zero hm
      simpa [m0, alternating, f] using init
  · simp at reach; contradiction
  next k ih =>
    have ok : X i ∈ Ico a r := ⟨start.1, lt_of_not_ge done⟩
    have safe := init.safe D.narrow ((D.bound _ start).trans D.small)
    obtain ⟨w, step⟩ := D.advance i j p σ ok init
    have first : X j ∈ Icc a (r + 1) :=
      ⟨by linarith [safe.1.1, start.1], by linarith [safe.1.2]⟩
    have reach' : r ≤ X j + (k : ℝ) * (ρ / 2) := by
      rw [Nat.cast_succ] at reach
      linarith only [reach, safe.1.1]
    obtain ⟨n, f, h0, h1, tail⟩ := ih first (init.step step) reach'
    let g : ℕ → ι := fun m => Nat.casesOn m i f
    have shift (m : ℕ) : g (m+1) = f m := rfl
    refine ⟨n+1, g, rfl, h0, tail.endPoint, ?_, ?_, ?_, ?_⟩
    · rintro (_ | m) hm
      · exact ok.2
      exact tail.before m (Nat.lt_of_succ_lt_succ hm)
    · rintro (_ | m) hm
      · exact start
      exact tail.core m (Nat.le_of_succ_le_succ hm)
    · rintro (_ | m) hm
      · simpa [alternating, shift, h0, show g 0 = i from rfl] using init
      have eq : alternating p (m+1) = alternating (1-p) m := by
        unfold alternating
        rw [pow_succ]
        ring
      rw [eq, pow_succ, mul_assoc, neg_one_mul]
      exact tail.state m (Nat.le_of_succ_le_succ hm)
    rw [Finset.sum_range_succ', shift, show g 0 = i from rfl]
    have eq (m : ℕ) : (-1 : ℝ) ^ (m + 1) * σ = (-1) ^ m * -σ := by rw [pow_succ]; ring
    simp only [eq, shift, pow_zero, one_mul, h0, h1]
    have paid := tail.total
    rw [h0] at paid
    linarith only [paid, step]

end SquarePacking.WastedSpace.SharpWaste.Charging
