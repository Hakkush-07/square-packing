module

public import SquarePacking.WastedSpace.SharpWaste.HalfStarts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common translation and phase for the good part of the slab

Take the translation of the left wall and the accumulated drift
of any good start. Only good starts must have small tilt.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem slab_drift :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle →
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      ∀ {s l r t a b H : ℝ} (F : TransverseFlow v s), s ∈ Icc l r → t ∈ Icc l r →
      a ≤ b → 0 < H → H ≤ slopeCutoffAngle → ∀ {G : Set ℝ}, G.Nonempty → G ⊆ Icc a b →
      (∀ y ∈ G, ∀ u ∈ Icc l r, ‖capField tile δ (F.sectionPath y u)‖ ≤ H) →
      let W := Restart.swept F (windowDensity tile) a b l r
      let q := sourceIntegral F t (windowSource tile δ .vertical)
      ∃ X Q : ℝ, ∀ y ∈ G,
        |F.position t y - y - X| ≤ C * W ∧ |q y - Q| ≤ C * H * W := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  obtain ⟨J, hj, flow⟩ := packing_flow
  refine ⟨8 * A + J, by positivity, ?_⟩
  intro ι tile hd δ hp hs v s l r t a b H F anchor ht ab ph hh G ex sub low W q
  obtain ⟨z, hz⟩ := ex
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs' .vertical
  have cw : Continuous (windowDensity tile) := continuous_hole_charge _ 200
  have lr := anchor.1.trans anchor.2
  have nw : 0 ≤ W := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) _ _ lr
  have vel : windowCost F a b l r v ≤ J * W := cost_from_density F ab lr cv cw
    (fun p _ => (gv p).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hj.le))
  have cg : ContDiff ℝ 1 (signedField tile δ) := (contDiff_signedField tile hd hp).of_le (by simp)
  have src : windowCost F a b l r (signedField tile δ) ≤ A * W := by
    apply cost_from_density F ab lr cg cw
    intro p _
    have h := (fderiv ℝ (signedField tile δ) p).le_opNorm (1, 0)
    rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
    exact h.trans ((grad tile hd hp hs' p).1.trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) ha.le))
  refine ⟨F.position t a - a, q z, ?_⟩
  intro y hy
  have good (i) (hi : i ∈ ({y, z} : Set ℝ)) (u) (hu : u ∈ Icc l r) :
      |signedField tile δ (TransportDirection.vertical.physical (F.sectionPath i u))| ≤ H := by
    have mem : i ∈ G := by
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl <;> assumption
    exact (Complex.abs_re_le_norm _).trans (low i mem u hu)
  refine ⟨(position_variation F cv t (sub hy)).trans ((tube_le_window F cv ab anchor ht).trans
    (vel.trans (mul_le_mul_of_nonneg_right (by linarith) nw))), ?_⟩
  apply (source_compare F hd hp hs (sub hy) (sub hz) anchor ht ph.le hh good).trans
  exact (mul_le_mul_of_nonneg_left src (by positivity : 0 ≤ 8 * H)).trans
    (by linarith only [mul_nonneg (mul_nonneg hj.le ph.le) nw])

end SquarePacking.WastedSpace.SharpWaste
