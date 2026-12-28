module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TestSpan
import Mathlib.Tactic.Linarith

/-! # A positive cutoff on the restarted comparison and on long tails -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ μ ρ η κ B H : ℝ}
    {Q : Tube tile δ} {R : Work}

/-- Subtract μ after applying the comparison cap. This gives a smaller
profile than subtracting it inside the cap, loses at most μ and leaves
all the trajectories and the interpolation intervals unchanged. -/
def trim (Q : Tube tile δ) (keep : Bool) (μ : ℝ) : Tube tile δ :=
  { Q with transform := fun p => if keep then Q.transform p else cut μ (Q.transform p) }

theorem trim_value (Q : Tube tile δ) (R : Work) (keep : Bool) (μ t : ℝ) :
    (trim Q keep μ).value R t =
      if keep then Q.value R t else cut μ (Q.value R t) := rfl

theorem trim_ready (h : Q.Ready R ρ η κ B H) (keep : Bool) (μ : ℝ) :
    (trim Q keep μ).Ready R ρ η κ B H := by
  refine ⟨⟨h.order,h.time,h.anchor,h.weight,h.wide,h.room,h.slow,h.floor,?_⟩,
    h.start,h.stop,h.timeOrder,h.left,h.right,h.slabs,h.cont,h.flat,h.phase,
    h.tiny,h.capped,h.accuracy⟩
  intro x y
  cases keep
  · exact (cut_lipschitz μ _ _).trans (h.contract x y)
  exact h.contract x y

theorem trim_total (Q : Tube tile δ) (R : Work) (keep : Bool) (μ : ℝ) :
    (trim Q keep μ).total R ≤ Q.total R := by
  apply mul_le_mul_right
  apply variation_mono
  intro x _ y _
  cases keep
  · exact cut_lipschitz μ _ _
  exact le_rfl

theorem trim_jump (h : Q.Ready R ρ η κ B H) (nm : 0 ≤ μ) (keep side : Bool) :
    (trim Q keep μ).jump R side ≤ Q.jump R side := by
  have inside : R.edge side ∈ Icc Q.l Q.r := by
    cases side <;> simp only [Work.edge, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      constructor <;> linarith [h.start,h.stop,h.timeOrder]
  have nw := (show (0 : ℝ) ≤ 12 by norm_num).trans (h.wide.trans (h.room _ inside))
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ nw
  rw [trim_value]
  split
  · exact le_rfl
  rw [cut, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ nm).trans (le_abs_self _)) (abs_nonneg _)

variable {α : Type} (T : α → Tube tile δ) (keep : α → Bool)

/-- A true flag retains the entire profile. -/
def trimmed (μ : ℝ) (i : α) := trim (T i) (keep i) μ

theorem trim_parallel {T : α → Tube tile δ} (dis : Parallel T) (μ : ℝ) :
    Parallel (trimmed T keep μ) := dis

theorem trim_finite {T : α → Tube tile δ} {U : α → Work}
    (fin : ∀ i, (T i).total (U i) ≠ ∞) (μ : ℝ) (i : α) :
    (trimmed T keep μ i).total (U i) ≠ ∞ :=
  ne_top_of_le_ne_top (fin i) (trim_total ..)

end SquarePacking.WastedSpace.Transition
