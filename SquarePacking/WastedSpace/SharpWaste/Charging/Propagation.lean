module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SectionFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Propagation from a single staggered contact

It suffices to have a good patch about each center near the
seed level. The same section pays for every junction.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {i j : ι} {a r t ρ A σ : ℝ} {H : ℝ → ℝ}

def Patches (X Y : ι → ℝ) (a r t ρ : ℝ) (H : ℝ → ℝ) :=
  ∀ i, X i ∈ Icc a r → |Y i - t| ≤ 1 → ∃ G,
    Patch (fun k => X k - X i) (fun k => Y k - Y i) G (fee H ρ (X i)) ∧
      G i ∧ ∀ j, |X j - X i| ≤ 2 → |Y j - Y i| ≤ 2 → G j

theorem SectionFee.strip (D : SectionFee H a r ρ A) (localData : Patches X Y a r t ρ H) :
    Strip X Y a r t ρ (52 * A / ρ ^ 2) (spent H a ρ A) := by
  refine ⟨D.pos, D.narrow, D.spent_max, fun _ hx => D.spent_le hx, ?_⟩
  intro i j p σ hx S
  have hr : X i ∈ Icc a r := ⟨hx.1, hx.2.le⟩
  have lim := (D.spent_le (x := X i) ⟨hx.1, by linarith [hx.2]⟩).trans D.spent_max
  obtain ⟨dx, dy, left, right⟩ := S.safe D.narrow lim
  obtain ⟨G, P, hi, near⟩ := localData i hr left
  have hj := near j (abs_le.mpr (by constructor <;> linarith [D.pos, dx.1, dx.2]))
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp left, abs_le.mp right]))
  obtain ⟨k, step⟩ := P.advance hi hj D.pos D.narrow (D.fee_small hr) S.sign dx dy
  exact ⟨k, step.trans (D.pay hx.1 (by linarith [dx.1]))⟩

theorem SectionFee.continue_seed (D : SectionFee H a r ρ A)
    (localData : Patches X Y a r ((Y i + Y j) / 2) ρ H)
    (start : X i ∈ Icc a r) (sign : |σ| = 1)
    (off : X j - X i ∈ Icc ρ (1 - ρ))
    (height : σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4)) :
    ∃ n f, f 0 = i ∧ f 1 = j ∧
      Rows X Y f n a r ((Y i + Y j) / 2) (X j - X i) ρ σ (spent H a ρ A) := by
  have pr := D.pos
  have sr := D.narrow
  have x : |X j - X i| ≤ 1 - ρ := abs_le.mpr ⟨by linarith [off.1, off.2], off.2⟩
  have y : |Y j - Y i| ≤ 5 / 4 := by
    have eq := abs_of_pos (show 0 < σ * (Y j - Y i) by linarith [height.1])
    rw [abs_mul, sign, one_mul] at eq
    exact eq.trans_le height.2
  obtain ⟨G, P, hi, near⟩ := localData i start
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp y]))
  have hj := near j (by linarith) (by linarith)
  have h := (P.signed sign).pitch hi hj pr (by linarith)
    (by nlinarith [D.fee_small start]) (by simp) (by linarith) (by simp)
    (by rw [abs_mul, sign]; linarith) (by simpa using x)
    (by simpa using (show 0 < σ * (Y j - Y i) by linarith [height.1]))
    (by simpa using (show σ * (Y j - Y i) ≤ 3 / 2 by linarith [height.2]))
  have sq : σ ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
  simp only [sub_self, mul_zero, sub_zero] at h
  rw [show σ * (Y j - Y i) - 1 = σ * (Y j - Y i - σ) by linarith only [sq],
    abs_mul, sign, one_mul] at h
  have nn : 0 ≤ ∫ u in Icc a (X i), H u := integral_nonneg D.nn
  have v : |Y j - Y i - σ| ≤ 2 * spent H a ρ A (X i) := by
    apply h.trans
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (D.fee_le start) (by norm_num : (0:ℝ) ≤ 4)) pr.le)
    unfold spent
    rw [show 4 * (A / (ρ / 2)) / ρ = 2 * (4 * A / ρ ^ 2) by ring]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  exact (D.strip localData).continue_rows ⟨start.1, by linarith [start.2]⟩
    (initial_state sign off v (by linarith [abs_nonneg (Y j - Y i - σ)]))

end SquarePacking.WastedSpace.SharpWaste.Charging
