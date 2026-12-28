module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ShortLaunch
public import SquarePacking.WastedSpace.SharpWaste.Spans.SectionBoard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A short affine fit supplies the phase and tilt at launch

The trace tolerance is chosen after h. The uniform bound on
scaled tilt is independent of that trace tolerance.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L δ K J A ρ ξ D h γ W N U e k α s r l a b : ℝ}
    {P : Packing (Fin n) L L}

theorem direction_anchor {d : TransportDirection}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) s)
    {z : Point} (time : l + 2 ≤ r) (ht : z.2 ∈ Icc l r)
    (ab : a ≤ b) (len : F.position z.2 b - F.position z.2 a = W)
    (inside : z.1 ∈ Icc (F.position z.2 a) (F.position z.2 b))
    (dist : ∀ u ∈ Icc l r, |F.position u b - F.position u a - W| ≤ γ * W)
    (budget : Restart.swept F (windowDensity P.pinwheelCompletion ∘ d.physical) a b l r ≤
      N * (e * U))
    (pu : 0 < U) (pe : 0 < e) (nk : 0 ≤ k) (small : α ≤ 1)
    (range : W ∈ Icc (U / 2) (3 * U))
    (slow : (1 + γ) * W * (k * e) ≤ 1 / 8)
    (scale : 3 * k ≤ D) (accuracy : 36 * (1 + 12 * Real.pi) * α ≤ h)
    (data : Launch K J A ρ ξ D h γ (e * U) W δ)
    (price : ShortPrice K J A ρ D (3 * (k + 1)) N)
    (fit : TraceFit P d δ (3 * U) α e z)
    (cap : ‖capField P.pinwheelCompletion δ (d.physical z)‖ ≤ k * e) :
    ∃ Q, ShortTube F a b l r z.2 (reading P.pinwheelCompletion δ d z)
      K J A ρ ξ D h γ (e * U) k e Q := by
  have short := len.trans_le range.2
  obtain ⟨m,tilt,q,unit,phase⟩ :=
    fit.anchor hl hp hs inside short cap
  have pg := data.taper
  have pw := data.size
  have ph := data.tolerance
  refine short_tube data price (by positivity) time ht ab len dist budget ?_
    ((mul_le_mul_of_nonneg_left m (by positivity)).trans slow) ?_ unit ?_ k e
  · rw [len] at tilt
    apply tilt.trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl small) pe.le) pw.le)
    apply le_trans (mul_le_mul_of_nonneg_right range.2 (by positivity))
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left m pw.le).trans
    linarith only [mul_le_mul_of_nonneg_right scale (mul_pos pe pu).le,
      mul_le_mul_of_nonneg_right range.2 (mul_nonneg nk pe.le)]
  apply phase.trans
  linarith only [mul_le_mul_of_nonneg_right accuracy (show 0 ≤ e * U ^ 2 by positivity),
    mul_le_mul_of_nonneg_right range.1 (show 0 ≤ h * e * U by positivity)]

end SquarePacking.WastedSpace.SharpWaste.Spans
