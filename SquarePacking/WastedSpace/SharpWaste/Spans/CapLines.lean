module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common bound for both line directions

The inclination is the norm of two smooth components. Taking the
norm after bounding their differences also covers zeros of the field.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

def Controlled (q : Point → ℝ) (w : Point → ℝ≥0∞) :=
  ∀ x y t : ℝ, ENNReal.ofReal |q (y,t) - q (x,t)| ≤ ∫⁻ z in uIcc x y, w (z,t)

theorem component_controlled (d : TransportDirection) {f b : Point → ℝ}
    (cf : ContDiff ℝ 1 f) (bound : ∀ p, ‖fderiv ℝ f p‖ ≤ b p) :
    Controlled (f ∘ d.physical) (fun p => ENNReal.ofReal (b (d.physical p))) := by
  intro x y t
  let g := d.sectionVelocity f
  have cg : ContDiff ℝ 1 g := by
    cases d
    · exact cf.neg
    · exact cf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have der (r) : HasDerivAt (fun z => g (z,t)) (transverseDerivative g (r,t)) r :=
    (cg.differentiable_one _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))
  have eq : |(f ∘ d.physical) (y,t) - (f ∘ d.physical) (x,t)| = |g (y,t) - g (x,t)| := by
    cases d
    · change |f (y,t) - f (x,t)| = |-f (y,t) - -f (x,t)|
      rw [neg_sub_neg,abs_sub_comm]
    rfl
  rw [eq]
  have c : Continuous (fun z => transverseDerivative g (z,t)) :=
    (continuous_transverseDerivative cg).comp (continuous_id'.prodMk continuous_const)
  exact (displacement c der x y).trans (lintegral_mono fun z =>
    ENNReal.ofReal_le_ofReal ((section_derivative d cf (z,t)).trans (bound _)))

def magnitude {ι : Type} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (p : Point) := ‖capField tile δ (d.physical p)‖

theorem cap_lines {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {b : Point → ℝ} (mb : Measurable b)
    (one : ∀ p, ‖fderiv ℝ (signedField tile δ) p‖ ≤ b p)
    (two : ∀ p, ‖fderiv ℝ (smoothComponent tile (crossCap δ)) p‖ ≤ b p)
    (d : TransportDirection) :
    Controlled (magnitude tile δ d) (fun p =>
      ENNReal.ofReal (b (d.physical p)) + ENNReal.ofReal (b (d.physical p))) := by
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans
      ((norm_capVector hp hs q).trans_le (min_le_right ..))
  intro x y t
  have r := component_controlled d ((contDiff_signedField tile hd hp).of_le (by simp)) one x y t
  have i := component_controlled d
    ((smoothComponent_regular hd hp.le cross).1.of_le (by simp)) two x y t
  have k := (abs_norm_sub_norm_le (capField tile δ (d.physical (y,t)))
    (capField tile δ (d.physical (x,t)))).trans (Complex.norm_le_abs_re_add_abs_im _)
  have m : Measurable (fun z => ENNReal.ofReal (b (d.physical (z,t)))) :=
    (mb.comp (d.physical.continuous.measurable.comp
      (measurable_id'.prodMk measurable_const))).ennreal_ofReal
  rw [lintegral_add_left m]
  exact (ENNReal.ofReal_le_ofReal k).trans
    ((ENNReal.ofReal_add_le ..).trans (add_le_add r i))

/-- The same integrable majorant works on either leg, including outside the board. -/
theorem packing_lines :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
    let q := magnitude P.pinwheelCompletion δ d
    ∃ w : Point → ℝ≥0∞, Measurable w ∧
      (∫⁻ p, w p) ≤ ENNReal.ofReal (C * P.waste) ∧
      Controlled q w ∧ Controlled (q ∘ Prod.swap) (w ∘ Prod.swap) := by
  obtain ⟨C,hc,grad⟩ := field_gradients
  let a := (diskArea 10).toReal
  have na : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨2 * C * (1 + a),by positivity,?_⟩
  intro n L δ P hl hp hs d q
  have hd := P.pinwheelCompletion_disjoint hl hl
  let b := fun p => C * wasteAt P.pinwheelCompletion p
  have mb : Measurable b := measurable_const.mul (measurable_wasteAt _)
  have k := cap_lines hd hp hs mb (fun p => (grad _ hd hp hs p).1)
    (fun p => (grad _ hd hp hs p).2.1)
  have m := (mb.comp d.physical.continuous.measurable).ennreal_ofReal
  refine ⟨_,m.add m,?_,k d,?_⟩
  · have vol := P.volume_pinwheelCompletion_uncovered hl
    obtain ⟨it,wt⟩ := integral_wasteAt _ (vol.trans_ne ENNReal.ofReal_ne_top)
    have j : Integrable (fun p => C * wasteAt P.pinwheelCompletion (d.physical p)) :=
      ((physical_volume d).integrable_comp_of_integrable it).const_mul C
    have nw := P.waste_nonneg hl hl
    change (∫⁻ p, (ENNReal.ofReal (b (d.physical p)) + ENNReal.ofReal (b (d.physical p)))) ≤ _
    have mb' : Measurable (fun p => ENNReal.ofReal (b (d.physical p))) := m
    rw [lintegral_add_left mb']
    unfold b
    rw [← ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun _ =>
      mul_nonneg hc.le ENNReal.toReal_nonneg),integral_const_mul,integral_physical,wt,vol,
      ENNReal.toReal_ofReal nw]
    change ENNReal.ofReal (C * (a * P.waste)) + ENNReal.ofReal (C * (a * P.waste)) ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_nonneg hc.le nw]
  cases d
  · exact k .horizontal
  exact k .vertical
end SquarePacking.WastedSpace.SharpWaste.Spans
