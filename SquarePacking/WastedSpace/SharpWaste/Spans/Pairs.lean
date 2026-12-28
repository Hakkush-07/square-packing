module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compare the physical angle difference to the tested return

An error at the high point is required only where a pair is used.
The upper error at the displaced point is paid in area, without
transporting eligibility or discarding additional endpoints.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

variable {v q : Point → ℝ} {u A D K : ℝ} {w : Point → ℝ≥0∞}
    {G : TransverseFlow v u} {V : ℝ → ℝ → ℝ}

variable {χ ψ : ℝ → ℝ} {H J : ℝ → ℝ → ℝ≥0∞} {h : ℝ}

def above (V : ℝ → ℝ → ℝ) (q : Point → ℝ) (t x : ℝ) :=
  ENNReal.ofReal (V t x - q (x,t))

/-- H is the angle gain on the chosen pairs, J the loss allowed at the high endpoint. -/
def Pairs (q : Point → ℝ) (V : ℝ → ℝ → ℝ) (χ ψ : ℝ → ℝ) (h D : ℝ)
    (H J : ℝ → ℝ → ℝ≥0∞) :=
  ∀ t x, H t x ≠ 0 → χ x = 1 ∧ ψ t = 1 ∧ ENNReal.ofReal (q (x,t) - V t x) ≤ J t x ∧
    ∃ y, |y - (t + h)| ≤ D ∧ H t x ≤ ENNReal.ofReal (q (x,t) - q (x,y))

theorem Pairs.step (p : Pairs q V χ ψ h D H J)
    (hor : Controlled q w) (vert : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap))
    (na : 0 ≤ A) (vel : ∀ z, |v z| ≤ A) (t x : ℝ) :
    2 * H t x ≤ dropAt V G χ ψ h t x +
      2 * (J t x + (nearCost w A D h t x + above V q (t+h) (move G t (t+h) x))) := by
  by_cases zero : H t x = 0
  · simp [zero]
  obtain ⟨c,a,hi,y,near,le⟩ := p t x zero
  let z := move G t (t+h) x
  have b : H t x ≤ ENNReal.ofReal (max (V t x - V (t+h) z) 0) +
      (J t x + (nearCost w A D h t x + above V q (t+h) z)) := by
    apply le.trans
    have cost := near_cost (G := G) hor vert na vel h t x y near
    apply le_trans _ (add_le_add le_rfl (add_le_add hi (add_le_add cost le_rfl)))
    unfold above
    apply le_trans _ (ENNReal.ofReal_add_le .. |>.trans
      (add_le_add le_rfl (ENNReal.ofReal_add_le .. |>.trans
        (add_le_add le_rfl (ENNReal.ofReal_add_le ..)))))
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ max (V t x - V (t+h) z) 0 + (_ +
      (|q (z,t+h) - q (x,y)| + (V (t+h) z - q (z,t+h))))
    linarith only [le_max_left (V t x - V (t+h) z) (0 : ℝ),
      le_abs_self (q (z,t+h) - q (x,y))]
  rw [dropAt,c,a,mul_one,mul_one,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,← mul_add]
  exact mul_le_mul_right b _

def pairError (V : ℝ → ℝ → ℝ) (q v : Point → ℝ) (J : ℝ → ℝ → ℝ≥0∞)
    (w : Point → ℝ≥0∞) (K A D h : ℝ) :=
  bulk J + ((ENNReal.ofReal (2 * (A * |h|)) + ENNReal.ofReal (2 * D)) * (∫⁻ p, w p) +
    (bulk (above V q) + ENNReal.ofReal K * (ENNReal.ofReal |h| * ∫⁻ t, lineFlux v t)))

theorem Pairs.integrated (p : Pairs q V χ ψ h D H J)
    (hor : Controlled q w) (vert : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap))
    (mw : Measurable w) (nd : 0 ≤ D) (na : 0 ≤ A) (vel : ∀ z, |v z| ≤ A)
    (cv : ContDiff ℝ 1 v) (m : Measurable (Function.uncurry V))
    (cap : ∀ t x, V t x ≤ K) (pos : ∀ z, 0 ≤ q z)
    (c : Cut χ) (a : Cut ψ) (mj : Measurable (Function.uncurry J)) :
    2 * bulk H ≤ tested V G χ ψ h + 2 * pairError V q v J w K A D h := by
  have b := bulk_mono (p.step (G := G) hor vert na vel)
  rw [bulk_mul,bulk_add (measurable_drop cv m c a h),bulk_mul,bulk_add mj,
    bulk_add (near_measurable mw A D h)] at b
  apply b.trans
  apply add_le_add le_rfl
  apply mul_le_mul_right
  apply add_le_add le_rfl
  exact add_le_add (near_total mw na nd h).le
    (moved_cost G cv (above V q) (fun t x => ENNReal.ofReal_le_ofReal
      ((sub_le_self _ (pos _)).trans (cap t x))) h)

end SquarePacking.WastedSpace.SharpWaste.Spans
