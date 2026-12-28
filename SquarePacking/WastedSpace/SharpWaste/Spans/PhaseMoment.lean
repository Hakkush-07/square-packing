module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy and the weighted phase integral on a span

The phase correction is bounded separately from the weighted
rise. The two share the same unweighted angle difference.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

theorem phase_weight {z p C M d : ℝ} {R U : ℝ≥0∞}
    (pp : 0 < p) (nz : 0 ≤ z) (cap : p * z ≤ C) (nm : 0 ≤ M) (pd : 0 < d)
    (phase : ENNReal.ofReal (p * z) ≤ R + U) :
    ENNReal.ofReal p * ENNReal.ofReal (z^2) ≤
      ENNReal.ofReal (C / p) * (ENNReal.ofReal (C / d) * ENNReal.ofReal M +
        (ENNReal.ofReal (weight d M) * R + U)) := by
  have nc := (mul_nonneg pp.le nz).trans cap
  have h := (ENNReal.ofReal_le_ofReal (weight_loss pd nm (mul_nonneg pp.le nz) cap)).trans
    (ENNReal.ofReal_add_le ..)
  rw [mul_div_right_comm,ENNReal.ofReal_mul (div_nonneg nc pd.le),
    ENNReal.ofReal_mul (weight_range pd nm).1] at h
  have a := mul_le_mul_right phase (ENNReal.ofReal (weight d M))
  rw [mul_add] at a
  have b := ENNReal.ofReal_le_ofReal (weight_range pd nm).2
  rw [ENNReal.ofReal_one] at b
  have k := a.trans (add_le_add le_rfl ((mul_le_mul_left b U).trans_eq (one_mul U)))
  refine le_trans ?_ (mul_le_mul_right (h.trans (add_le_add le_rfl k)) _)
  rw [← ENNReal.ofReal_mul pp.le,← ENNReal.ofReal_mul (div_nonneg nc pp.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [show p * z^2 = z * (p*z) by ring]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ pp).mpr (by linarith only [cap]))
    (mul_nonneg pp.le nz)

theorem phase_total {I G : Set ℝ} {X Y : Point → ℝ} {M u : ℝ → ℝ}
    {p C d A B : ℝ} (mg : MeasurableSet G)
    (mx : Measurable X) (my : Measurable Y) (mm : Measurable M)
    (pp : 0 < p) (pd : 0 < d)
    (data : ∀ z ∈ G, p * |u z| ≤ C ∧ 0 ≤ M z ∧
      ENNReal.ofReal (p * |u z|) ≤
        (∫⁻ l in I, ENNReal.ofReal (rise (X (l, z)) (Y (l, z)))) +
        ENNReal.ofReal A + ENNReal.ofReal B *
        ∫⁻ l in I, ENNReal.ofReal (difference (X (l, z)) (Y (l, z)))) :
    ENNReal.ofReal p * (∫⁻ z in G, ENNReal.ofReal (u z ^ 2)) ≤
    ENNReal.ofReal (C / p) * (ENNReal.ofReal (C / d) * (∫⁻ z in G, ENNReal.ofReal (M z)) +
      (iterated I G (fun z => ENNReal.ofReal (weight d (M z.2)) *
        ENNReal.ofReal (rise (X z) (Y z))) +
        (ENNReal.ofReal A * volume G + ENNReal.ofReal B * pairMass I G X Y difference))) := by
  have md : Measurable (fun z => ENNReal.ofReal (difference (X z) (Y z))) :=
    (continuous_abs.measurable.comp (my.sub mx)).ennreal_ofReal
  have me : Measurable (fun z => ENNReal.ofReal A + ENNReal.ofReal B *
      ∫⁻ l in I, ENNReal.ofReal (difference (X (l, z)) (Y (l, z)))) :=
    measurable_const.add (measurable_const.mul md.lintegral_prod_left')
  have mv : Measurable (fun z => ENNReal.ofReal (C / d) * ENNReal.ofReal (M z)) :=
    measurable_const.mul mm.ennreal_ofReal
  unfold pairMass
  rw [← iterated_eq md]
  unfold iterated
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setLIntegral_const,← lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left measurable_const,← lintegral_add_right _ me,
    ← lintegral_const_mul' (ENNReal.ofReal (C / d)) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left mv,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' mg
  intro z hz
  obtain ⟨cap,nm,h⟩ := data z hz
  rw [add_assoc] at h
  have k := phase_weight pp (abs_nonneg _) cap nm pd h
  rw [sq_abs] at k
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact k

end SquarePacking.WastedSpace.SharpWaste.Spans
