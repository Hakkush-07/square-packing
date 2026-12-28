module

public import SquarePacking.WastedSpace.SharpWaste.SourceCompare
public import SquarePacking.WastedSpace.SharpWaste.LabelWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Source oscillation paid from the entering budget

Only the two endpoint labels are required to have small individual
costs. Between them the full swept density is integrable.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem source_budget :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s) {D}, EntryBudget tile δ d F r D →
      ∀ {a b y z t u H : ℝ}, y ∈ Icc a b → z ∈ Icc a b → t ∈ Icc s r → u ∈ Icc s r →
      0 < H → H ≤ δ / 2 → D y ≤ H → D z ≤ H →
      let q := windowSource tile δ d
      |sourceIntegral F t q y - sourceIntegral F u q z| ≤
        C * H * (∫ i in Icc a b, D i) + |t - u| * (4 * H ^ 2) := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  refine ⟨8 * A, by positivity, ?_⟩
  intro ι tile hd δ hp hs d v s r F D budget a b y z t u H hy hz ht hu ph hh dy dz q
  obtain ⟨_, _, flow⟩ := packing_flow
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  have cap : H ≤ slopeCutoffAngle := by linarith
  have low (i) (hi : i ∈ ({y, z} : Set ℝ)) (x) (hx : x ∈ Icc s r) :
      |signedField tile δ (d.physical (F.sectionPath i x))| ≤ H := by
    have h : D i ≤ H := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl <;> assumption
    exact (Complex.abs_re_le_norm _).trans (((budget.low i (h.trans hh) x hx).1).trans h)
  apply (abs_sub_le _ (sourceIntegral F t q z) _).trans
  apply add_le_add
  · let w := windowDensity tile ∘ d.physical
    let g := signedField tile δ ∘ d.physical
    have cg : ContDiff ℝ 1 (signedField tile δ) := (contDiff_signedField tile hd hp).of_le (by simp)
    have cf : ContDiff ℝ 1 g := cg.comp d.physical.toContinuousLinearEquiv.contDiff
    have gr (p) (_ : p ∈ sweptRegion F a b s r) : |transverseDerivative g p| ≤ A * w p := by
      have h := (fderiv ℝ g p).le_opNorm (1, 0)
      rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
      exact h.trans ((d.norm_fderiv_physical cg.differentiable_one p).trans_le
        ((grad tile hd hp hs' _).1.trans
          (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) ha.le)))
    have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
    have ab := hy.1.trans hy.2
    have sr := ht.1.trans ht.2
    obtain ⟨ii, eq⟩ := label_mass F cv cw a b sr
    have m : Restart.swept F w a b s r ≤ ∫ i in Icc a b, D i :=
      eq.symm.trans_le (integral_mono ii budget.integrable.integrableOn budget.density)
    apply (source_compare F hd hp hs hy hz (left_mem_Icc.mpr sr) ht ph.le cap low).trans
    have cost := (cost_from_density F ab sr cf cw gr).trans (mul_le_mul_of_nonneg_left m ha.le)
    exact (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 8 * H)).trans_eq (by ring)
  apply source_time F (window_source_regular hd hp hs d).1.continuous ht hu
  intro x hx
  have h := low z (by simp) x hx
  have cmp := secant_difference h (show |(0 : ℝ)| ≤ H by simpa using ph.le) cap
  rw [Real.cos_zero, inv_one, sub_zero] at cmp
  exact cmp.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * H)).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste
