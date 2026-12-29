module

public import SquarePacking.Deficiency.MovingWindows.Long
public import SquarePacking.Deficiency.MovingWindows.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining the two families at fixed lattice offsets

The only short-step quantities left in the inequality are the two
point values of the potential and penalty, the two end strips, and the
weighted variation of the reference on the full step. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

/-- Endpoint penalty, end strips, and the two uses of the moving slope.
The minimum Jacobian j remains on both uses of the slope. -/
def remainder (Q : Tube tile δ) (J u v j : ℝ) (s a : ℝ → ℝ) :=
  ENNReal.ofReal (J * endWaste Q u v) + distance Q.M a Q.l Q.r +
    2 * (ENNReal.ofReal j * variation Q.M s Q.l Q.r)

theorem combine {α β : Type*} [Fintype α] [Fintype β] {ρ η J ε : ℝ}
    {Q : α → Tube tile δ} {S : β → Tube tile δ} {R : α → Work} {T : β → Work}
    {B : β → ℝ} {s : β → ℝ → ℝ} {u v : β → ℝ}
    (work : ∀ i, Selected (S i) (T i) ρ η (B i))
    (edge : ∀ i, ends (S i) (T i).first (T i).last ≤
      ENNReal.ofReal (J * endWaste (S i) (u i) (v i)))
    {pay : α ⊕ β → ℝ≥0∞} (budget : (∑ i, pay i) ≤ ENNReal.ofReal ε)
    (long : ∀ i, total (Q i) (R i) (fun _ => 0) ≤ pay (.inl i) +
      reference (Q i) (R i) (fun _ => 0))
    (short : ∀ i, total (S i) (T i) (s i) ≤ pay (.inr i) + reference (S i) (T i) (s i))
    {ν μ : ℝ} (order : ν ≤ μ) (cap : ℝ) (a : β → ℝ → ℝ) (j : β → ℝ) (hj : ∀ i, j i ≤ 1) :
    (∑ i, bands (Q i) (R i) ν μ) +
      (∑ i, ENNReal.ofReal (j i) * jump (S i) cap (s i) (a i)) ≤
      ENNReal.ofReal ε + ∑ i, remainder (S i) J (u i) (v i) (j i) (s i) (a i) := by
  have left (i) : bands (Q i) (R i) ν μ ≤ pay (.inl i) := by
    rw [bands_eq _ _ order]
    simpa only [reference_zero, add_zero] using long i
  have right (i) : ENNReal.ofReal (j i) * jump (S i) cap (s i) (a i) ≤
      pay (.inr i) + remainder (S i) J (u i) (v i) (j i) (s i) (a i) := by
    apply (step (work i) (short i) cap (a i) (hj i)).trans
    exact add_le_add le_rfl (add_le_add (add_le_add (edge i) le_rfl) le_rfl)
  apply (add_le_add (Finset.sum_le_sum fun i _ => left i)
    (Finset.sum_le_sum fun i _ => right i)).trans
  rw [Finset.sum_add_distrib, ← add_assoc]
  rw [Fintype.sum_sum_type] at budget
  exact add_le_add budget le_rfl

end SquarePacking.Deficiency.MovingWindows
