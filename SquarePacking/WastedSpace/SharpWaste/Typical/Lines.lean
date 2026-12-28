module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Visit
public import SquarePacking.WastedSpace.SharpWaste.Typical.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the mean charge to simultaneous line estimates
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter Real

/-- The choice of c precedes the choice of any set of labels.
Use Excess.control for the variation spent on such a set. -/
def Lines {ι : Type} (tile : ι → UnitSquare) (δ : ℝ) (j : TransportDirection)
    (x a r u v τ q : ℝ) (bill : (ℝ → ℝ) → Prop) :=
  ∃ c : ℝ → ℝ, bill c ∧ Measurable c ∧ (∀ y, 0 ≤ c y) ∧ Excess c a (x ^ 30) (q * u) ∧
  ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (2 * q * x ^ 30) ∧
    ∀ y ∈ Icc 0 (x ^ 30), y ∉ X →
      Principal (traceLine tile δ j y) (fun t => magnitude tile δ j (y,t)) x (c y) a r u v τ

theorem Survey.lines {n : ℕ} {L δ x a M r ε d B U N u v τ q β ζ : ℝ}
    {P : Packing (Fin n) L L} {j : TransportDirection}
    {bill : (ℝ → ℝ) → Prop} (s : Survey P δ j x r M ε d B U N bill)
    (px : 0 < x) (pm : 0 < M) (pe : 0 < ε) (pu : 0 < u) (pq : 0 < q)
    (tiny : 9 * u < a) (ma : a + u ≤ M) (cut : a + u < x ^ 5)
    (ev : ε ≤ v) (et : ε ≤ τ) (fine : β ≤ u) (ok : Room a M r u v q β ζ ε)
    (pd : 0 < d) (nn : 0 ≤ N) (hd : |d - √(2 * a)| < ζ)
    (hb : |B - 2 * a| < ζ) (hn : |N - 2 * a / 3| < ζ) :
    Lines P.pinwheelCompletion δ j x a r u v τ q bill := by
  obtain ⟨_,_,_,T,η,σ,κ,_,_,ps,ls,_,lk,tol,c,pay,mc,nc,mean,X,cx,all⟩ := s
  have pb := pe.trans_le ok.small
  have pa : 0 < a := by linarith
  have size := (section_fraction pm pe).1
  have cost : Excess c a (x ^ 30) (q * u) := by
    refine excess_of_mean mc nc pa.le pb.le (by positivity) (by positivity)
      (by positivity) cx (mean.trans (ENNReal.ofReal_le_ofReal ?_)) ?_ ok.budget
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [ok.small,ok.close,(abs_lt.mp hb).2,pb]
    intro y hy out
    obtain ⟨reg,test,p,b,h,w⟩ := all y hy out
    have lb := (w.visit reg test px pe tol ok (by linarith) (by linarith)
      (by linarith) pd nn hd hn).2
    linarith only [lb,w.price,w.floor]
  obtain ⟨Y,cy,bound⟩ := cost.upper mc pu
  refine ⟨c,pay,mc,nc,cost,X ∪ Y,?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add cx cy).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      linarith only [mul_le_mul_of_nonneg_right ok.width (by positivity : 0 ≤ x ^ 30)])
  intro y hy out
  obtain ⟨reg,test,p,b,h,w⟩ := all y hy (fun e => out (Or.inl e))
  have cheap := bound y (fun e => out (Or.inr e))
  obtain ⟨hit,lb⟩ := w.visit reg test px pe tol ok (by linarith) (by linarith)
    (by linarith) pd nn hd hn
  have upper := w.energy test px pe ps tol ok (by positivity) ma cut pd nn hd hn cheap
  exact w.principal px pu tiny cut (lk.trans et)
    ((ENNReal.ofReal_le_ofReal (by linarith only [ev,ls])).trans reg.energy)
    upper cheap hit lb fine

end SquarePacking.WastedSpace.SharpWaste.Typical
