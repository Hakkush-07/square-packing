module

public import SquarePacking.WastedSpace.SharpWaste.Charging.PaidSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite persistence estimates

The sum of all pitch errors and the sum of the inclinations
are controlled even when the number of tiles is unbounded
across windows. The last center marks the stopping point.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {f : ℕ → ι} {n : ℕ} {a r t p ρ σ A : ℝ}
  {H : ℝ → ℝ} {i j : ι}

def rowError (A ρ : ℝ) := 52 * A / ρ ^ 2

structure Run (X Y θ : ι → ℝ) (f : ℕ → ι) (n : ℕ) (r t p ρ σ B : ℝ) : Prop where
  pos : 0 < ρ
  narrow : ρ ≤ 1 / 10
  small : B ≤ ρ / 2
  endPoint : r ≤ X (f n)
  state : ∀ m ≤ n, RowState X Y (f m) (f (m+1)) t (alternating p m) ρ ((-1) ^ m * σ) B
  pitch : (∑ m ∈ Finset.range n, stepError X Y ((-1) ^ m * σ) (f m) (f (m+1)) (f (m+2))) ≤ B
  angle : (∑ m ∈ Finset.range n, θ (f m)) ≤ B

theorem Paid.run (D : Paid X Y θ a r t ρ A H)
    (R : Rows X Y f n a r t p ρ σ (spent H a ρ A)) :
    Run X Y θ f n r t p ρ σ (rowError A ρ) := by
  let c := fun m => spent H a ρ A (X (f m))
  have bound (m) (hm : m ≤ n) : c m ≤ rowError A ρ := D.cost.spent_le (R.core m hm)
  have init : 0 ≤ c 0 := (abs_nonneg _).trans (R.state 0 (Nat.zero_le n)).first
  have total : c n - c 0 ≤ rowError A ρ := (sub_le_self _ init).trans (bound n le_rfl)
  refine ⟨D.cost.pos, D.cost.narrow, D.cost.spent_max, R.endPoint, ?_, R.total.trans total, ?_⟩
  · intro m hm
    have S := R.state m hm
    have le := bound m hm
    exact ⟨S.sign, S.spacing, S.offset.trans le, S.first.trans le, S.second.trans le⟩
  apply le_trans _ total
  rw [← Finset.sum_range_sub c n]
  apply Finset.sum_le_sum
  intro m hm
  have lt := Finset.mem_range.mp hm
  have left := (R.core m lt.le).1
  have safe := (R.state m lt.le).safe D.cost.narrow ((bound m lt.le).trans D.cost.spent_max)
  have pr := D.cost.pos
  have angle := D.angle (f m) ⟨left, (R.before m lt).le⟩ safe.2.2.1
  have nn : 0 ≤ fee H ρ (X (f m)) := fee_dominates D.cost.cont pr (fun _ _ => D.cost.nn _)
  apply angle.trans
  apply le_trans _ (D.cost.pay (y := X (f (m + 1))) left (by linarith [safe.1.1]))
  rw [le_div_iff₀ pr, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [D.cost.narrow]) nn

theorem Paid.start (D : Paid X Y θ a r ((Y i + Y j) / 2) ρ A H)
    (atSeed : X i ∈ Icc a r) (sign : |σ| = 1) (off : X j - X i ∈ Icc ρ (1 - ρ))
    (height : σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4)) :
    ∃ n f, f 0 = i ∧ f 1 = j ∧
      Run X Y θ f n r ((Y i + Y j) / 2) (X j - X i) ρ σ (rowError A ρ) := by
  obtain ⟨n, f, hi, hj, R⟩ :=
    D.cost.continue_seed D.patches atSeed sign off height
  exact ⟨n, f, hi, hj, D.run R⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
