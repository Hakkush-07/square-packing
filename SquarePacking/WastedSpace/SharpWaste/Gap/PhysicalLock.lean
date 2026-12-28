module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Locking the vertical phase on a single region of the board -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {n : ℕ} {L γ a b l u M e α δ ε : ℝ}
    {P : Packing (Fin n) L L} {H : Finset (Fin n)} {D E : Set Point}

/-- The constant is chosen once, independently of the packing. -/
def frameFactor : ℝ := Classical.choose one_class.{0}

theorem frameFactor_pos : 0 < frameFactor := (Classical.choose_spec one_class.{0}).1

def lineThreshold (γ : ℝ) := frameFactor * (|γ| / 2)

theorem threshold_pos (pos : 0 < |γ|) : 0 < lineThreshold γ :=
  mul_pos frameFactor_pos (half_pos pos)

theorem high_class (pos : 0 < |γ|) (small : |γ| ≤ 1 / 20)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) :
    OneClass (turned γ P.tile) H (lineThreshold γ) :=
  (Classical.choose_spec one_class.{0}).2.2
    (q := turned γ P.tile) (framed_disjoint P.disjoint .vertical (highFrame γ))
    (half_pos pos) (by linarith) (high_separation high low)

/-- Only the board data are used here. The waste is charged on the
ten-unit enlargement and the flatness test on a separate region D. -/
theorem physical_lock (hl : 0 ≤ L) (pos : 0 < |γ|) (angle : |γ| ≤ 1 / 20)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2)
    (md : MeasurableSet D) (fd : volume D ≠ ∞) (me : MeasurableSet E) (fe : volume E ≠ ∞)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (tiny : ε ≤ 1 / 32)
    (nd : 0 ≤ δ) (small : α ≤ 2 * ε * δ) (shift : halfHeight γ ≤ M / e)
    (width : 0 < b - a) (tall : 2 * halfHeight γ ≤ u - l)
    (cover : ∀ p ∈ region γ a b l u, box p (M / e) ⊆ D)
    (flat : ∀ z ∈ D, z ∉ E → horizontalFlat P.pinwheelCompletion M e α z)
    (waste : volume (frameHoles P.tile (region γ (a - 10) (b + 10) (l - 10) (u + 10))) ≤
      ENNReal.ofReal (lineThreshold γ * ε ^ 2 * min (b - a) (u - l) / 100))
    (bad : volume.real (offHigh P.tile H (region γ a b l u)) +
      (δ * volume.real D + volume.real E) ≤ ε ^ 2 * (b - a) * (u - l)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧
      (∫ z in region γ a b l u, affineError P.tile (highFrame γ) w z) ≤
        16483 * ε * ((b - a) * (u - l)) := by
  obtain ⟨pn,ph,prod⟩ := halfHeight_bounds pos angle
  have ne : 0 ≤ halfHeight γ := by linarith
  have factor : frameFactor ≤ 1 := (Classical.choose_spec one_class.{0}).2.1
  have cap : lineThreshold γ * halfHeight γ ≤ 1 := by
    have le : lineThreshold γ ≤ |γ| :=
      (mul_le_of_le_one_left (half_pos pos).le factor).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right le ne).trans prod
  have bd : FrameBudget (turned γ P.tile) H a b l u (lineThreshold γ) (halfHeight γ) ε
      (phaseException P H γ a b l u ε) := by
    refine ⟨width,tall,ph,tol,tiny,threshold_pos pos,cap,high_class pos angle high low,?_,
      phaseException_measurable hl ..,?_,fun _ hx _ hy => phase_occupied hx hy⟩
    · rwa [padded_area]
    exact (phase_exception_size hl P H md fd me fe pm pe tol nd small shift cover flat).trans
      (ENNReal.ofReal_le_ofReal bad)
  have upright (i) (hi : i ∈ H) : (turned γ P.tile i).angle = 0 := sub_eq_zero.mpr (high i hi)
  have dis := framed_disjoint P.disjoint .vertical (highFrame γ)
  obtain ⟨w,unit,cost⟩ := bd.mean dis upright (low_relative low) (by positivity)
    (by linarith) pn rfl (phase_comparison hl high)
  exact ⟨w,unit,by rw [region_error]; exact cost⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
