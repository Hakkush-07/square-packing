module

public import SquarePacking.WastedSpace.SharpWaste.SectionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compare two fits through a material map

Use the good half of the starting interval. Pull the second fit back
to this set, allowing an arbitrary displacement and constant phase
correction. Only their fluctuations affect the slope comparison.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

private theorem pull_fit (H K : ℝ → ℂ) (F q : ℝ → ℝ) {b : ℂ} (hb : ‖b‖ = 1)
    (s a Q y : ℝ) :
    sectionError H (drifted b s (-a) (-Q)) s y ≤
      sectionError K b s (F y) + pathResidual H K F q y +
        2 * Real.pi * |q y - Q + s * (F y - y - a)| := by
  have step := point_transport K H (fun _ => y) (fun _ => -q y) hb s (-a) (-Q) (F y)
  have eq : pathResidual K H (fun _ => y) (fun _ => -q y) (F y) =
      pathResidual H K F q y := by
    unfold pathResidual
    rw [← mul_one ‖_ - _‖, ← norm_gridPhase (q y), ← norm_mul, sub_mul, mul_assoc,
      ← gridPhase_add, neg_add_cancel, gridPhase_zero, mul_one, norm_sub_rev]
  rwa [eq, show -q y - -Q + s * (y - F y - -a) =
    -(q y - Q + s * (F y - y - a)) by ring, abs_neg] at step

/-- The increment and the good set may depend on the pair. The Jacobian
lower bound is required only on that set, at the target time. -/
theorem pair_transport_bounded (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (t : ℝ) {x r d s u : ℝ} (hd : 0 < d) (hd' : d ≤ r / 4)
    (band : 2 * d * |s - u| ≤ 1 / 4)
    {G : Set ℝ} (mg : MeasurableSet G) (sub : G ⊆ Icc x (x + 2 * r))
    (size : r ≤ volume.real G) (fin : volume (F.position t '' G) ≠ ⊤)
    (jac : ∀ y ∈ G, 1 / 2 ≤ F.jacobian t y)
    {H K : ℝ → ℂ} (mh : Measurable H) {M : ℝ} (nh : ∀ y, ‖H y‖ ≤ M)
    (mk : Measurable K) (nk : ∀ y, ‖K y‖ ≤ M)
    {c b : ℂ} (hc : ‖c‖ = 1) (hb : ‖b‖ = 1)
    (q : ℝ → ℝ) (a Q : ℝ) {R : ℝ → ℝ} (ir : IntegrableOn R G)
    (cost : ∀ y ∈ G, pathResidual H K (F.position t) q y +
      2 * Real.pi * |q y - Q + u * (F.position t y - y - a)| ≤ R y) :
    r * d * |s - u| ≤ 3 * ((∫ y in G, sectionError H c s y) +
      (2 * (∫ y in F.position t '' G, sectionError K b u y) + ∫ y in G, R y)) := by
  let b' := drifted b u (-a) (-Q)
  apply (compare_slopes_bounded hd hd' band mg sub size hc b' H mh nh).trans
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) (by norm_num)
  have der (y) (_ : y ∈ G) := (F.hasDerivAt_position hv t y).hasDerivWithinAt (s := G)
  have inj := (F.bijective t).injective.injOn (s := G)
  have ik := integrableOn_sectionError_bounded mk nk hb u fin
  have ii := (integrableOn_image_iff_integrableOn_abs_deriv_smul mg der inj _).mp ik
  have ih := integrableOn_sectionError_bounded mh nh ((norm_drifted b u (-a) (-Q)).trans hb) u
    ((measure_mono sub).trans_lt measure_Icc_lt_top).ne
  change (∫ y in G, sectionError H b' u y) ≤ _
  rw [integral_image_eq_integral_abs_deriv_smul mg der inj, ← integral_const_mul,
    ← integral_add' (ii.const_mul 2) ir]
  apply setIntegral_mono_on ih ((ii.const_mul 2).add ir) mg
  intro y hy
  simp only [Pi.add_apply, smul_eq_mul, abs_of_pos (F.jacobian_pos _ _)]
  have nn : 0 ≤ sectionError K b u (F.position t y) := norm_nonneg _
  linarith only [pull_fit H K (F.position t) q hb u a Q y, cost y hy,
    mul_le_mul_of_nonneg_right (jac y hy) nn]

theorem pair_transport (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (t : ℝ) {x r d s u : ℝ} (hd : 0 < d) (hd' : d ≤ r / 4)
    (band : 2 * d * |s - u| ≤ 1 / 4)
    {G : Set ℝ} (mg : MeasurableSet G) (sub : G ⊆ Icc x (x + 2 * r))
    (size : r ≤ volume.real G) (fin : volume (F.position t '' G) ≠ ⊤)
    (jac : ∀ y ∈ G, 1 / 2 ≤ F.jacobian t y)
    {H K : ℝ → ℂ} (mh : Measurable H) (nh : ∀ y, ‖H y‖ = 1)
    (mk : Measurable K) (nk : ∀ y, ‖K y‖ = 1)
    {c b : ℂ} (hc : ‖c‖ = 1) (hb : ‖b‖ = 1)
    (q : ℝ → ℝ) (a Q : ℝ) {R : ℝ → ℝ} (ir : IntegrableOn R G)
    (cost : ∀ y ∈ G, pathResidual H K (F.position t) q y +
      2 * Real.pi * |q y - Q + u * (F.position t y - y - a)| ≤ R y) :
    r * d * |s - u| ≤ 3 * ((∫ y in G, sectionError H c s y) +
      (2 * (∫ y in F.position t '' G, sectionError K b u y) + ∫ y in G, R y)) :=
  pair_transport_bounded F hv t hd hd' band mg sub size fin jac mh (fun y => (nh y).le)
    mk (fun y => (nk y).le) hc hb q a Q ir cost

end SquarePacking.WastedSpace.SharpWaste
