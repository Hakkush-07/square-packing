module

public import SquarePacking.WastedSpace.SharpWaste.Spans.RemotePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the two phase residuals

The source integrals use the common entering time. Subtract them at
the two ends of the span, then compare the two paths. The only
remaining ambiguity is an integer, whose size is tested separately.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

private theorem phase_step {A B C : ℂ} {u v H : ℝ}
    (a : ‖A * gridPhase u - C‖ ≤ H) (b : ‖B * gridPhase v - C‖ ≤ H) :
    ‖A - B * gridPhase (v - u)‖ ≤ 2 * H := by
  rw [← mul_one ‖_ - _‖,← norm_gridPhase u,← norm_mul,sub_mul,mul_assoc,
    ← gridPhase_add,sub_add_cancel]
  exact (norm_sub_le_norm_sub_add_norm_sub _ C _).trans
    (by rw [norm_sub_rev C]; linarith)

theorem phase_pair {A B C : ℂ} {u v p H E : ℝ} (nc : ‖C‖ = 1)
    (a : ‖A - C * gridPhase u‖ ≤ 2 * H) (b : ‖B - C * gridPhase v‖ ≤ 2 * H)
    (diff : ‖B - A * gridPhase p‖ ≤ E) :
    4 * integerDistance (v - u - p) ≤ 4 * H + E := by
  have h : ‖A * gridPhase p - C * gridPhase (u + p)‖ ≤ 2 * H := by
    rw [gridPhase_add,← mul_assoc,← sub_mul,norm_mul,norm_gridPhase,mul_one]
    exact a
  have eq : ‖C * gridPhase v - C * gridPhase (u + p)‖ = boundaryPhaseDefect (v-u-p) := by
    rw [← mul_sub,norm_mul,nc,one_mul,boundaryPhaseDefect,← mul_one ‖_ - 1‖,
      ← norm_gridPhase (u+p),← norm_mul,sub_mul,one_mul,← gridPhase_add,
      show v - u - p + (u + p) = v by ring]
  apply (boundaryPhaseDefect_bounds _).1.trans
  rw [← eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ B _).trans
  rw [norm_sub_rev _ B]
  apply (add_le_add b (norm_sub_le_norm_sub_add_norm_sub _ (A * gridPhase p) _)).trans
  linarith only [h,diff]

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

def phaseGain {ι : Type} {tile : ι → UnitSquare} {δ s : ℝ} {d : TransportDirection}
    (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s) (y t z : ℝ) :=
  sourceIntegral F t (windowSource tile δ d) (F.label (z,y)) -
    sourceIntegral F y (windowSource tile δ d) (F.label (z,y))

theorem PathData.phase (data : PathData f u cost S G x y a p σ H)
    (hy : y ∈ Icc s r) {t z : ℝ} (ht : t ∈ Icc s r)
    (safe : Safe f.flow cost y p H (p / x) z) :
    let q := phaseSection P.pinwheelCompletion d
    ‖q y z - q t (move f.flow y t z) * gridPhase (phaseGain f.flow y t z)‖ ≤ 2 * H := by
  let l := f.flow.label (z,y)
  have low := data.budget.low l (safe.1.trans data.low)
  have a := (low y hy).2.2.2
  have b := (low t ht).2.2.2
  unfold pathResidual at a b
  rw [show f.flow.position y l = z from f.flow.position_label (z,y)] at a
  exact phase_step (a.trans safe.1) (b.trans safe.1)

end SquarePacking.WastedSpace.SharpWaste.Spans
