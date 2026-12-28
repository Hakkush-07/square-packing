module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CapLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two short segments from the low point to the displaced point

There is no regularity or density hypothesis on the choice of the
low point. Only its spacing from the high point enters.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

variable {v q : Point → ℝ} {u A D K : ℝ} {w : Point → ℝ≥0∞}
    {G : TransverseFlow v u} {V : ℝ → ℝ → ℝ}

theorem travel (G : TransverseFlow v u) (na : 0 ≤ A) (vel : ∀ p, |v p| ≤ A) (t x h : ℝ) :
    |move G t (t+h) x - x| ≤ A * |h| := by
  have b := ((rebase G t).lipschitz_trajectory (L := ⟨A,na⟩)
    (fun p => (Real.norm_eq_abs _).trans_le (vel p)) x).dist_le_mul (t+h) t
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,(rebase G t).initial] at b
  exact b

def nearCost (w : Point → ℝ≥0∞) (A D h t x : ℝ) :=
  lineError w (A * |h|) x (t+h) + lineError (w ∘ Prod.swap) D (t+h) x

theorem near_cost (hor : Controlled q w) (vert : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap))
    (na : 0 ≤ A) (vel : ∀ p, |v p| ≤ A) (h t x y : ℝ) (near : |y - (t + h)| ≤ D) :
    ENNReal.ofReal |q (move G t (t+h) x,t+h) - q (x,y)| ≤ nearCost w A D h t x := by
  have hi := (hor x (move G t (t+h) x) (t+h)).trans (in_line (travel G na vel t x h))
  have lo := (vert (t+h) y x).trans (in_line near)
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ (q (x,t+h)) _)).trans
  apply (ENNReal.ofReal_add_le ..).trans
  rw [abs_sub_comm (q (x,t+h))]
  exact add_le_add hi lo

theorem near_measurable (mw : Measurable w) (A D h : ℝ) :
    Measurable (Function.uncurry (nearCost w A D h)) := by
  have a := (line_measurable mw (A * |h|)).comp
    (measurable_snd.prodMk (measurable_fst.add_const h))
  have b := (line_measurable (mw.comp measurable_swap) D).comp
    ((measurable_fst.add_const h).prodMk measurable_snd)
  exact a.add b

theorem near_total (mw : Measurable w) (na : 0 ≤ A) (nd : 0 ≤ D) (h : ℝ) :
    (∫⁻ t, ∫⁻ x, nearCost w A D h t x) =
      (ENNReal.ofReal (2 * (A * |h|)) + ENNReal.ofReal (2 * D)) * ∫⁻ p, w p := by
  have b : Measurable (Function.uncurry
      (fun t x => lineError (w ∘ Prod.swap) D (t+h) x)) :=
    (line_measurable (mw.comp measurable_swap) D).comp
      ((measurable_fst.add_const h).prodMk measurable_snd)
  have m (t : ℝ) : Measurable (fun x => lineError (w ∘ Prod.swap) D (t+h) x) :=
    b.comp (measurable_const.prodMk measurable_id')
  unfold nearCost
  simp_rw [lintegral_add_right _ (m _)]
  rw [lintegral_add_right _ b.lintegral_prod_right, line_total_swap mw nd,
    line_total mw (by positivity),add_mul]

end SquarePacking.WastedSpace.SharpWaste.Spans
