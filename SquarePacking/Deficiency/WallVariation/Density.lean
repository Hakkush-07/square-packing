module

public import SquarePacking.Deficiency.WallVariation.Pairs
public import SquarePacking.WastedSpace.SharpWaste.Spans.RowLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common density for motion along and across a path

Apply the gradient estimate to both components before taking the
norm. This also controls a trajectory passing through a zero. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallVariation

open WastedSpace.SharpWaste

open Spans Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ l : ℝ} {dir : TransportDirection}
    {v : Point → ℝ} (F : TransverseFlow v l)
open scoped Interval

private theorem component (hv : ContDiff ℝ 1 v) (speed : ∀ p, ‖v p‖ ≤ 1)
    {f b : Point → ℝ} (cf : ContDiff ℝ 1 f)
    (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ b p) (d : TransportDirection) (a y t : ℝ) :
    ENNReal.ofReal |f (d.physical (F.position t a,t)) - f (d.physical (F.position y a,y))| ≤
      ∫⁻ x in uIcc y t, ENNReal.ofReal (b (d.physical (F.position x a,x))) := by
  let p := fun x => (F.position x a,x)
  let g := fun x => fderiv ℝ f (d.physical (p x)) (d.physical (v (p x),1))
  have cp : Continuous p := (F.continuous_trajectory a).prodMk continuous_id'
  have cg : Continuous g := ((cf.continuous_fderiv one_ne_zero).comp
    (d.physical.continuous.comp cp)).clm_apply
      (d.physical.continuous.comp ((hv.continuous.comp cp).prodMk continuous_const))
  have der (x) : HasDerivAt (fun x => f (d.physical (p x))) (g x) x := by
    have dp : HasDerivAt p (v (p x),1) x := (F.velocity x a).prodMk (hasDerivAt_id' x)
    exact (cf.differentiable_one _).hasFDerivAt.comp_hasDerivAt x
      (d.physical.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt x dp)
  apply (Spans.displacement cg der y t).trans
  apply lintegral_mono
  intro x
  have h := (fderiv ℝ f (d.physical (p x))).le_opNorm (d.physical (v (p x),1))
  rw [d.physical.norm_map, Prod.norm_mk, norm_one, max_eq_right (speed _), mul_one,
    Real.norm_eq_abs] at h
  exact ENNReal.ofReal_le_ofReal (h.trans (grad _))

/-- Coordinates are (time, height), in both estimates. -/
def Along (q : Point → ℝ) (w : Point → ℝ≥0∞) :=
  ∀ {v : Point → ℝ} {l : ℝ} (F : TransverseFlow v l), ContDiff ℝ 1 v →
    (∀ p, ‖v p‖ ≤ 1) → ∀ y t z, ENNReal.ofReal |q (t,move F y t z) - q (y,z)| ≤
      ∫⁻ x in uIcc y t, w (x,move F y x z)

private theorem along_cap
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {b : Point → ℝ} (mb : Measurable b)
    (one : ∀ p, ‖fderiv ℝ (signedField tile δ) p‖ ≤ b p)
    (two : ∀ p, ‖fderiv ℝ (smoothComponent tile (crossCap δ)) p‖ ≤ b p)
    (d : TransportDirection) :
    Along (magnitude tile δ (across d)) (fun p =>
      ENNReal.ofReal (b ((across d).physical p)) +
        ENNReal.ofReal (b ((across d).physical p))) := by
  intro v l F hv speed y t z
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans
      ((norm_capVector hp hs q).trans_le (min_le_right ..))
  have re := component F hv speed ((contDiff_signedField tile hd hp).of_le (by simp))
    one d (F.label (z,y)) y t
  have im := component F hv speed
    ((smoothComponent_regular hd hp.le cross).1.of_le (by simp))
    two d (F.label (z,y)) y t
  rw [show F.position y (F.label (z,y)) = z from F.position_label (z,y)] at re im
  have k := (abs_norm_sub_norm_le (capField tile δ (d.physical (move F y t z,t)))
    (capField tile δ (d.physical (z,y)))).trans (Complex.norm_le_abs_re_add_abs_im _)
  have m : Measurable (fun x => ENNReal.ofReal (b ((across d).physical (x,move F y x z)))) :=
    (mb.comp ((across d).physical.continuous.comp (continuous_id'.prodMk
      (F.continuous_trajectory (F.label (z,y))))).measurable).ennreal_ofReal
  rw [cross_magnitude, cross_magnitude, lintegral_add_left m]
  apply (ENNReal.ofReal_le_ofReal k).trans
  apply (ENNReal.ofReal_add_le ..).trans
  cases d <;> exact add_le_add re im

/-- One budget per packing, valid on every local rectangle. -/
theorem density :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
    let q := magnitude P.pinwheelCompletion δ (across d)
    ∃ w : Point → ℝ≥0∞, Measurable w ∧
      (∫⁻ p, w p) ≤ ENNReal.ofReal (C * P.waste) ∧
      Along q w ∧ Controlled (q ∘ Prod.swap) (w ∘ Prod.swap) := by
  obtain ⟨C,hc,grad⟩ := field_gradients
  let a := (diskArea 10).toReal
  have na : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨2 * C * (1 + a),by positivity,?_⟩
  intro n L δ P hl hp hs d q
  have hd := P.pinwheelCompletion_disjoint hl hl
  let b := fun p => C * wasteAt P.pinwheelCompletion p
  have mb : Measurable b := measurable_const.mul (measurable_wasteAt _)
  have one := fun p => (grad P.pinwheelCompletion hd hp hs p).1
  have two := fun p => (grad P.pinwheelCompletion hd hp hs p).2.1
  have m := (mb.comp (across d).physical.continuous.measurable).ennreal_ofReal
  refine ⟨_,m.add m,?_,along_cap hd hp hs mb one two d,?_⟩
  · have vol := P.volume_pinwheelCompletion_uncovered hl
    obtain ⟨it,wt⟩ := integral_wasteAt _ (vol.trans_ne ENNReal.ofReal_ne_top)
    have j : Integrable (fun p => C * wasteAt P.pinwheelCompletion ((across d).physical p)) :=
      ((physical_volume (across d)).integrable_comp_of_integrable it).const_mul C
    have nw := P.waste_nonneg hl hl
    have mb' : Measurable (fun p => ENNReal.ofReal (b ((across d).physical p))) := m
    change (∫⁻ p, (ENNReal.ofReal (b ((across d).physical p)) +
      ENNReal.ofReal (b ((across d).physical p)))) ≤ _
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
  · exact cap_lines hd hp hs mb one two .vertical
  exact cap_lines hd hp hs mb one two .horizontal

end SquarePacking.Deficiency.WallVariation
