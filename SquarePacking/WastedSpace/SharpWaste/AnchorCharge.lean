module

public import SquarePacking.WastedSpace.SharpWaste.Anchor
public import SquarePacking.WastedSpace.SharpWaste.PackingRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging a selected initial interval to its own holes

The signed field starts at zero. Even if a piece will stop early,
we may use its full column of labels for this charge. The full
columns are disjoint for distinct initial intervals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem anchor_charge :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      let tile := P.pinwheelCompletion
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      ∀ {s r a b : ℝ} (F : TransverseFlow v s), s ≤ -1 →
      ∀ {R α e T η : ℝ} (z : Point), z.2 ∈ Icc s r →
      z.1 ∈ Icc (F.position z.2 a) (F.position z.2 b) →
      F.position z.2 b - F.position z.2 a ≤ R → ShortFit tile δ R α e z →
      ‖capField tile δ z‖ ∈ Icc ((η + 3 * α) * e) (T * e) →
      (F.position z.2 b - F.position z.2 a) * (η * e) ≤
        C * Restart.swept F (windowDensity tile) a b s r := by
  obtain ⟨A, pa, grad⟩ := field_gradients
  obtain ⟨J, pj, flow⟩ := packing_flow
  let C := A + J
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C, pc, ?_⟩
  intro n L P hl δ hp hs tile v s r a b F start R α e T η z ht hx short fit band
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs .vertical
  have bound := (field_regular hd hp hs).2.2
  have dd : 2 * δ ≤ 1 := by linarith [Real.pi_le_four]
  have speed (p) : ‖v p‖ ≤ 1 := by
    simpa [v, TransportDirection.sectionVelocity] using (bound p).2.trans dd
  let f := signedField tile δ
  have cf : ContDiff ℝ 1 f := (contDiff_signedField tile hd hp).of_le (by simp)
  have cap (p) : |f p| ≤ 1 :=
    (Complex.abs_re_le_norm (capField tile δ p)).trans ((bound p).1.trans dd)
  let w := windowDensity tile
  have cw : Continuous w := continuous_hole_charge _ 200
  have cost (p) : ‖fderiv ℝ f p‖ + |transverseDerivative v p| ≤ C * w p := by
    rw [show C = A + J from rfl, add_mul]
    exact add_le_add ((grad tile hd hp hs p).1.trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity ..) pa.le))
      ((gv p).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity ..) pj.le))
  have eq : (∫ x in Icc a b, |f (x, s)|) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x _
    change |(capField tile δ (TransportDirection.vertical.physical (x, s))).re| = 0
    rw [(empty_entry P hl hp hs .vertical start x).1, Complex.zero_re, abs_zero]
  have high := material_integral F cv speed (w := fun p => C * w p) cf
    (continuous_const.mul cw)
    (fun _ => mul_nonneg pc.le ENNReal.toReal_nonneg) cap cost ⟨le_rfl, ht.1.trans ht.2⟩ ht a b
  rw [eq, zero_add, swept_multiple] at high
  have low := (fit.anchor hd hp hs hx short band.2).2.2.1
  have ci : Continuous (fun x => |f (x, z.2)|) :=
    (cf.continuous.comp (continuous_id'.prodMk continuous_const)).abs
  apply le_trans _ high
  have h := setIntegral_mono_on (μ := volume) (s := Icc (F.position z.2 a) (F.position z.2 b))
    (integrableOn_const (C := η * e) measure_Icc_lt_top.ne)
    ci.integrableOn_Icc measurableSet_Icc
    (fun x h => le_trans (by linarith only [band.1]) (low x h))
  rwa [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hx.1.trans hx.2)),
    smul_eq_mul] at h

end SquarePacking.WastedSpace.SharpWaste
