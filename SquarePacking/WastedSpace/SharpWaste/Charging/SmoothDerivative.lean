module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Lateral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normal derivative of the actual first component

Fubini reduces it to the line tests above. The derivative vanishes
off the kernel box, even at a zero of the nonnegative kernel.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ}

theorem sectionAngle_smooth
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (d : TransportDirection) : ContDiff ℝ 1 (sectionAngle tile δ d) :=
  contDiff_const.mul (((contDiff_signedField tile hd hp).of_le (by simp)).comp
    d.physical.toContinuousLinearEquiv.contDiff)

theorem sectionAngle_rate
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (d : TransportDirection) (p u : Point) :
    |fderiv ℝ (sectionAngle tile δ d) p u| =
      |fderiv ℝ (signedField tile δ) (d.physical p) (d.physical u)| := by
  have h := (((contDiff_signedField tile hd hp).differentiable (by simp)
    (d.physical p)).hasFDerivAt.comp p
    d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).const_smul (-d.sign)
  change |fderiv ℝ (-d.sign • (signedField tile δ ∘ d.physical)) p u| = _
  rw [h.fderiv,smul_apply,smul_eq_mul,abs_mul,
    show |-d.sign| = 1 by cases d <;> norm_num [TransportDirection.sign],one_mul]
  rfl

theorem smooth_derivative
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (d : TransportDirection) (p : Point) :
    IntegrableOn (lineIntegral tile δ d p) (side p.1) ∧
      |fderiv ℝ (sectionAngle tile δ d) p (0, 1)| ≤
        ∫ x in side p.1, |lineIntegral tile δ d p x| := by
  let g (z : Point) := rate d p z * scalar tile δ (d.physical z)
  have ig : Integrable g ((volume.restrict (side p.1)).prod (volume.restrict (side p.2))) := by
    rw [box_measure]
    exact (integrableOn_box (rate_cont d p) _ _).mul_bdd
      ((measurable_tileField tile hd _).comp d.physical.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => scalar_bound hd hp.le _)
  refine ⟨ig.integral_prod_left,?_⟩
  have zero (z) (hz : z ∉ box p (1 / 50)) : g z = 0 := by
    suffices rate d p z = 0 by simp [g,this]
    by_contra nz
    have h := rate_near (x := z.1) (y := z.2) nz
    exact hz (mem_box_iff.mpr (by
      rw [abs_sub_comm,abs_sub_comm z.2]; exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩))
  have eq : (∫ x in side p.1, lineIntegral tile δ d p x) = ∫ z, g z := by
    unfold lineIntegral
    rw [← integral_prod g ig,box_measure,setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  have li : LocallyIntegrable (scalar tile δ) volume :=
    locallyIntegrable_tileField tile hd _ hp.le (fun i => abs_signedCap_le hp.le (tile i))
  apply le_trans _ (abs_integral_le_integral_abs (f := lineIntegral tile δ d p))
  rw [eq,sectionAngle_rate hd hp]
  unfold scalar at li
  unfold signedField
  rw [fderiv_convolution_apply _ li,← integral_physical d]
  exact le_rfl

end SquarePacking.WastedSpace.SharpWaste.Charging
