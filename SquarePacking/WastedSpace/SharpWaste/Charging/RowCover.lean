module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finding a tile in either continued row

For a prescribed row take the last center on the left. Its
next neighbor in that row is two indices away.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {f : ℕ → ι} {n : ℕ} {r t p ρ σ B x : ℝ}

def NearRow (X Y θ : ι → ℝ) (x y B : ℝ) :=
  ∃ i, |X i - x| ≤ 11 / 20 ∧ |Y i - y| ≤ B ∧ θ i ≤ B

theorem Run.forward (R : Run X Y θ f n r t p ρ σ B) (m : ℕ) (hm : m ≤ n) :
    X (f m) < X (f (m + 1)) ∧ X (f (m + 1)) < X (f m) + 1 := by
  have dx := ((R.state m hm).safe R.narrow R.small).1
  constructor <;> linarith [R.pos, dx.1, dx.2]

theorem Run.cover (R : Run X Y θ f n r t p ρ σ B) (nn : ∀ i, 0 ≤ θ i)
    {k : ℕ} (hk : k ≤ n) (start : X (f k) ≤ x) (stop : x ≤ r - 2) :
    NearRow X Y θ x (t - ((-1) ^ k * σ) / 2) B := by
  classical
  let S := (Finset.range (n+1)).filter fun m =>
    X (f m) ≤ x ∧ (-1 : ℝ) ^ m = (-1) ^ k
  have mem (i : ℕ) : i ∈ S ↔ i ≤ n ∧ X (f i) ≤ x ∧ (-1 : ℝ) ^ i = (-1) ^ k := by
    simp [S]
  have ne : S.Nonempty := ⟨k, (mem k).mpr ⟨hk, start, rfl⟩⟩
  let m := S.max' ne
  obtain ⟨hm, left, parity⟩ := (mem m).mp (S.max'_mem ne)
  have next (j) (hj : j ≤ n) (below : X (f j) < r) : j < n :=
    lt_of_le_of_ne hj (by rintro rfl; exact below.not_ge R.endPoint)
  have h0 := next m hm (by linarith)
  have h1 := next (m+1) h0 (by linarith [(R.forward m hm).2])
  have h2 := next (m+2) h1 (by linarith [(R.forward m hm).2, (R.forward (m+1) h0).2])
  have eq : (-1 : ℝ) ^ (m+2) = (-1) ^ k := by rw [pow_add, parity]; ring
  have right : x < X (f (m+2)) := by
    by_contra! bad
    have le : m+2 ≤ m := S.le_max' _ ((mem _).mpr ⟨h2.le, bad, eq⟩)
    omega
  have done (j) (hj : j < n) (same : (-1 : ℝ) ^ j = (-1) ^ k)
      (close : |X (f j) - x| ≤ 11 / 20) :
      NearRow X Y θ x (t - ((-1) ^ k * σ) / 2) B := by
    refine ⟨f j, close, ?_, ?_⟩
    · rw [← same]; exact (R.state j hj.le).first
    exact (Finset.single_le_sum (f := fun l => θ (f l)) (fun _ _ => nn _)
      (Finset.mem_range.mpr hj)).trans R.angle
  have err := (Finset.single_le_sum
    (f := fun j => stepError X Y ((-1) ^ j * σ) (f j) (f (j+1)) (f (j+2)))
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.mem_range.mpr h0)).trans R.pitch
  have pitch : |X (f (m+2)) - X (f m) - 1| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans err
  by_cases close : x - X (f m) ≤ 11 / 20
  · exact done m h0 parity (abs_le.mpr ⟨by linarith, by linarith⟩)
  exact done _ h2 eq (abs_le.mpr ⟨by linarith,
    by linarith [abs_le.mp pitch, R.small, R.narrow]⟩)

end SquarePacking.WastedSpace.SharpWaste.Charging
