module

public import SquarePacking.SquareCovering.Sharp.Residual
public import SquarePacking.SquareCovering.Sharp.Exterior
public import SquarePacking.WastedSpace.SharpWaste.LabelWidth
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport from an exterior section with one common label budget -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

structure TransportBound (t : Fin n → UnitSquare) (L δ H : ℝ) (d : TransportDirection)
    {v : Point → ℝ} (F : TransverseFlow v s) (r : ℝ) (D : ℝ → ℝ) : Prop where
  measurable : Measurable D
  integrable : Integrable D
  nonneg : ∀ y, 0 ≤ D y
  mass : ∀ y, labelMass F (density t L 12 ∘ d.physical) s r y ≤ D y
  jac : ∀ y, ∀ u ∈ Icc s r, |F.jacobian u y - 1| ≤ D y
  angle : ∀ y, ∀ u ∈ Icc s r, let p := d.physical (F.sectionPath y u)
    ‖vector t L δ p‖ ≤ D y ∧ |speed t L δ p| ≤ D y
  phase : ∀ y, D y ≤ H → ∀ a ∈ Icc s r, ∀ b ∈ Icc s r,
    ‖tracked F t L δ H d y b - tracked F t L δ H d y a‖ ≤ D y

/-- One bound for every pair of times. Its integral is O(E), independent
of the cap, cutoff, direction and duration. The low-cost labels pay no
inverse cutoff factor in the phase error. -/
theorem transport :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ H : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
      0 ≤ H → H ≤ δ / 4 → ∀ (d : TransportDirection) {s r : ℝ},
      s ≤ -1 → s ≤ r →
      let v := d.sectionVelocity (speed t L δ)
      ContDiff ℝ 1 v ∧ Nonempty (TransverseFlow v s) ∧
      ∀ F : TransverseFlow v s, ∃ D, TransportBound t L δ H d F r D ∧
        (∫ y, D y) ≤ C * (n - L ^ 2 : ℝ) := by
  obtain ⟨K, hk, control⟩ := mass_control
  let A := 240 * kernelVariation * K
  have na : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) variation_nonneg) hk.le
  refine ⟨(A + 1) * (diskArea 12).toReal + (errorCost K).toReal + 1, by positivity, ?_⟩
  intro n t L δ H c hl opt hp small hh hd d s r start sr v
  have h := control hl c
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  obtain ⟨cv, _, existsF⟩ := flow c hl h hp hs d
  refine ⟨cv, existsF s, fun F => ?_⟩
  let m := labelMass F (density t L 12 ∘ d.physical) s r
  obtain ⟨cm, im, cost⟩ := label_integral c hl F cv d 12 sr
  have nm (y) : 0 ≤ m y := labelMass_nonneg F (fun _ => ENNReal.toReal_nonneg) _ _ y
  let G := {y | A * m y ≤ H}
  have mg : MeasurableSet G :=
    (isClosed_le (continuous_const.mul cm) continuous_const).measurableSet
  have est (y u) (hu : u ∈ Icc s r) : |F.jacobian u y - 1| ≤ A * m y ∧
      ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ A * m y ∧
      |speed t L δ (d.physical (F.sectionPath y u))| ≤ A * m y := by
    have b := material c hl hk.le h hp hs F (left_mem_Icc.mpr sr) y hu
    obtain ⟨z, w⟩ := entry_zero t L hp hs d start y
    simpa only [z, w, sub_zero] using b
  have jac (y) (hy : y ∈ G) (u) (hu : u ∈ Icc s r) : 1 / 2 ≤ F.jacobian u y := by
    have b : |F.jacobian u y - 1| ≤ H := (est y u hu).1.trans hy
    linarith [(abs_le.mp b).1]
  obtain ⟨R, mr, ir, nr, total, phase⟩ := residual c hl opt hk.le h hp hs small hh hd F mg jac
    (fun y hy u hu => (est y u hu).2.1.trans hy)
  let D := fun y => (A + 1) * m y + R y
  have dom (y) : A * m y ≤ D y := by unfold D; linarith [nm y, nr y]
  refine ⟨D, ⟨(measurable_const.mul cm.measurable).add mr, (im.const_mul _).add ir,
    fun y => (mul_nonneg na (nm y)).trans (dom y), fun y => ?_,
    fun y u hu => (est y u hu).1.trans (dom y),
    fun y u hu => ⟨(est y u hu).2.1.trans (dom y), (est y u hu).2.2.trans (dom y)⟩,
    fun y hy a ha b hb => (phase y ((dom y).trans hy) a ha b hb).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (nm y)))⟩, ?_⟩
  · change m y ≤ D y
    unfold D
    linarith only [mul_nonneg na (nm y), nr y]
  unfold D
  rw [integral_add (im.const_mul _) ir, integral_const_mul]
  have np : L ^ 2 ≤ (n : ℝ) := by simpa [sq] using c.area_le_card hl hl
  change (∫ y, m y) ≤ _ at cost
  linarith only [mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ A + 1), np, total]

variable {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

theorem TransportBound.image (budget : TransportBound t L δ H d F r D)
    (hv : ContDiff ℝ 1 v) {G : Set ℝ} (mg : MeasurableSet G) {t : ℝ} (ht : t ∈ Icc s r) :
    volume (F.position t '' G) ≤ volume G + ENNReal.ofReal (∫ y, D y) := by
  refine (section_image_le_measure_add_jacobian_error mg
    (fun y _ => (F.hasDerivAt_position hv t y).hasDerivWithinAt)).trans
    (add_le_add le_rfl ?_)
  rw [ofReal_integral_eq_lintegral_ofReal budget.integrable (ae_of_all _ budget.nonneg)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (budget.jac y t ht)

theorem TransportBound.width (budget : TransportBound t L δ H d F r D)
    (hv : ContDiff ℝ 1 v) {a b t : ℝ} (ab : a ≤ b) (ht : t ∈ Icc s r) :
    |F.position t b - F.position t a - (b - a)| ≤ ∫ y in Icc a b, D y := by
  have der (y) : HasDerivAt (fun u => F.position t u - u) (F.jacobian t y - 1) y :=
    (F.hasDerivAt_position hv t y).sub (hasDerivAt_id' _)
  have c : Continuous (fun y => F.jacobian t y - 1) :=
    ((F.continuous_jacobian hv).comp (continuous_const.prodMk continuous_id')).sub continuous_const
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    (c.intervalIntegrable (μ := volume) a b)
  rw [show F.position t b - F.position t a - (b - a) =
    F.position t b - b - (F.position t a - a) by ring, ← eq,
    intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc]
  exact abs_integral_le_integral_abs.trans (integral_mono c.abs.integrableOn_Icc
    budget.integrable.integrableOn fun y => budget.jac y t ht)

theorem TransportBound.shift (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    (budget : TransportBound t L δ H d F r D)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (speed t L δ)))
    {u₁ : ℝ} (ht : u₁ ∈ Icc s r) (x : ℝ) : |F.position u₁ x - x| ≤ ∫ y, D y := by
  let v := d.sectionVelocity (speed t L δ)
  have speed (p) : ‖v p‖ ≤ 1 := (velocity_norm t L hp d p).trans (by linarith [Real.pi_le_four])
  let y := min x (-1 - (u₁ - s))
  have zero (u) (hu : u ∈ Icc s u₁) : v (F.position u y, u) = 0 := by
    have h := (F.lipschitz_trajectory (L := 1) speed y).dist_le_mul u s
    rw [F.initial, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1),
      NNReal.coe_one, one_mul] at h
    have out : F.position u y ≤ -1 := by
      linarith [(abs_le.mp h).2, hu.2, show y ≤ -1 - (u₁ - s) from min_le_right ..]
    cases d with
    | vertical => exact neg_eq_zero.mpr (entry_zero t L hp hs .horizontal out u).2
    | horizontal => exact (entry_zero t L hp hs .vertical out u).2
  have cv : Continuous (fun u => v (F.position u y, u)) :=
    hv.continuous.comp ((F.continuous_trajectory y).prodMk continuous_id')
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => F.velocity u y)
    (cv.intervalIntegrable (μ := volume) s u₁)
  rw [F.initial, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_zero_of_forall_eq_zero zero] at eq
  have w := budget.width hv (show y ≤ x from min_le_left ..) ht
  rw [sub_eq_zero.mp eq.symm, show F.position u₁ x - y - (x - y) = F.position u₁ x - x by ring] at w
  exact w.trans (setIntegral_le_integral budget.integrable (ae_of_all _ budget.nonneg))

end SquarePacking.SquareCovering.Sharp
