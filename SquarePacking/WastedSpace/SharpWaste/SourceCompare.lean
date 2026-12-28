module

public import SquarePacking.WastedSpace.SharpWaste.LabelBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing two small paths across a possibly large middle

The scalar secant estimate is applied only to the endpoints.
Integrate the derivative of the signed field in between. This avoids
a cutoff in the source and any tilt assumption on intermediate paths.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s : ℝ} {ι : Type} {tile : ι → UnitSquare}

theorem source_time (F : TransverseFlow v s) {q : Point → ℝ} (cq : Continuous q)
    {l r t u A y : ℝ} (ht : t ∈ Icc l r) (hu : u ∈ Icc l r)
    (bound : ∀ x ∈ Icc l r, |q (F.position x y, x)| ≤ A) :
    |sourceIntegral F t q y - sourceIntegral F u q y| ≤ |t - u| * A := by
  have h : Continuous (fun x => q (F.position x y, x)) :=
    cq.comp ((F.continuous_trajectory y).prodMk continuous_id')
  have sub : uIcc u t ⊆ Icc l r := Icc_subset_Icc (le_min hu.1 ht.1) (max_le hu.2 ht.2)
  rw [sourceIntegral, sourceIntegral, intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable ..) (h.intervalIntegrable ..), ← Real.norm_eq_abs]
  simpa only [mul_comm A, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => q (F.position x y, x)) (a := u) (b := t) (C := A)
      (fun x hx => by rw [Real.norm_eq_abs]; exact bound x (sub (uIoc_subset_uIcc hx)))

theorem source_compare (F : TransverseFlow v s)
    {δ H : ℝ} {d : TransportDirection}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    {a b y z l r t : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (anchor : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (nh : 0 ≤ H) (cap : H ≤ slopeCutoffAngle)
    (low : ∀ i ∈ ({y, z} : Set ℝ), ∀ u ∈ Icc l r,
      |signedField tile δ (d.physical (F.sectionPath i u))| ≤ H) :
    let q := sourceIntegral F t (windowSource tile δ d)
    |q y - q z| ≤ 8 * H * windowCost F a b l r (signedField tile δ ∘ d.physical) := by
  let g := signedField tile δ ∘ d.physical
  let f := windowSource tile δ d
  have cg : ContDiff ℝ 1 g := ((contDiff_signedField tile hd hp).of_le (by simp)).comp
    d.physical.toContinuousLinearEquiv.contDiff
  have cf : Continuous f := (window_source_regular hd hp hs d).1.continuous
  have hc (i) : Continuous (fun u => f (F.position u i, u)) :=
    cf.comp ((F.continuous_trajectory i).prodMk continuous_id')
  let X := fun u => ∫ x in Icc (F.position u a) (F.position u b),
    |transverseDerivative g (x, u)|
  have cx : Continuous X := continuous_section_variation F cg (hy.1.trans hy.2)
  intro q
  unfold q sourceIntegral
  rw [← intervalIntegral.integral_sub ((hc y).intervalIntegrable ..)
    ((hc z).intervalIntegrable ..), ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp_rw [Real.norm_eq_abs]
  rw [uIoc, ← integral_Icc_eq_integral_Ioc, windowCost, ← integral_const_mul]
  apply le_trans _ (setIntegral_mono_set (cx.integrableOn_Icc.const_mul (8 * H))
    (ae_of_all _ fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall (Icc_subset_Icc (le_min anchor.1 ht.1) (max_le anchor.2 ht.2))))
  apply setIntegral_mono_on ((hc y).sub (hc z)).abs.integrableOn_Icc
    (cx.integrableOn_Icc.const_mul _) measurableSet_Icc
  intro u hu
  have hu' : u ∈ Icc l r := Icc_subset_Icc (le_min anchor.1 ht.1)
    (max_le anchor.2 ht.2) hu
  simp only [Pi.sub_apply, f, windowSource, sub_sub_sub_cancel_right]
  apply (secant_difference (low y (by simp) u hu') (low z (by simp) u hu') cap).trans
  have var (i) (hi : i ∈ Icc a b) : |g (F.position u i, u) - g (F.position u a, u)| ≤ X u :=
    section_variation cg u ((F.strictMono_position u).monotone.mapsTo_Icc hi)
  have cmp := abs_sub_le (g (F.position u y, u)) (g (F.position u a, u)) (g (F.position u z, u))
  rw [abs_sub_comm (g (F.position u a, u)) (g (F.position u z, u))] at cmp
  have bd : |g (F.position u y, u) - g (F.position u z, u)| ≤ X u + X u :=
    cmp.trans (add_le_add (var y hy) (var z hz))
  exact (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ 4 * H)).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste
