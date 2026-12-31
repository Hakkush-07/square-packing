module

public import SquarePacking.SquareCovering.Sharp.Regularity
public import SquarePacking.WastedSpace.SharpWaste.SectionMass
public import SquarePacking.SquareCovering.Rigidity.Current.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single integrable bound on distortion and changes of tilt -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection}

def density (t : Fin n → UnitSquare) (L r : ℝ) (p : Point) := (localMass t L r p).toReal

theorem continuous_density (t : Fin n → UnitSquare) (L r : ℝ) : Continuous (density t L r) := by
  unfold density localMass
  simp_rw [ENNReal.toReal_sum (fun _ _ => localWaste_ne_top _ _ _)]
  exact continuous_finsetSum _ fun i _ => continuous_hole_charge _ _

theorem density_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) (r : ℝ) :
    Integrable (density t L r) ∧
    ∫ p, density t L r p = (diskArea r).toReal * (n - L ^ 2 : ℝ) := by
  have a := (measurable_localMass t L r).aemeasurable (μ := volume)
  refine ⟨integrable_toReal_of_lintegral_ne_top a ?_, ?_⟩
  · rw [mass_integral c hl]
    exact ENNReal.mul_ne_top (diskArea_ne_top _) ENNReal.ofReal_ne_top
  unfold density
  rw [integral_toReal a (ae_of_all _ fun p => (localMass_ne_top t L r p).lt_top),
    mass_integral c hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (by simpa [sq] using c.area_le_card hl hl : L ^ 2 ≤ (n : ℝ)))]

theorem velocity_norm (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ) (d : TransportDirection)
    (p : Point) : ‖d.sectionVelocity (speed t L δ) p‖ ≤ 2 * δ := by
  have e := speed_bound t L hp (d.physical p)
  cases d <;> simpa [TransportDirection.sectionVelocity, TransportDirection.physical] using e

theorem label_integral (c : Covers t (rect L L)) (hl : 0 ≤ L) {v : Point → ℝ}
    (F : TransverseFlow v s) (cv : ContDiff ℝ 1 v) (d : TransportDirection)
    (a : ℝ) (lr : l ≤ r) :
    let m := labelMass F (density t L a ∘ d.physical) l r
    Continuous m ∧ Integrable m ∧ (∫ y, m y) ≤ (diskArea a).toReal * (n - L ^ 2 : ℝ) := by
  have cw := (continuous_density t L a).comp d.physical.continuous
  have nw (p) : 0 ≤ (density t L a ∘ d.physical) p := ENNReal.toReal_nonneg
  obtain ⟨iw, ew⟩ := density_integral c hl a
  have iw' := (physical_preserves d).integrable_comp_of_integrable iw
  obtain ⟨im, em⟩ := section_mass F cv cw nw iw' lr
  refine ⟨continuous_labelMass F cv cw lr, im, ?_⟩
  rw [em, ← ew, ← (physical_preserves d).integral_comp (physical_emb d)]
  exact setIntegral_le_integral iw' (ae_of_all _ nw)

/-- This estimate is local to the time band and works in both time directions.
The reference section can be anywhere, including a restart inside the board. -/
theorem material (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (anchor : s ∈ Icc l r)
    (y : ℝ) {u : ℝ} (hu : u ∈ Icc l r) :
    let B := (240 * kernelVariation * K) * labelMass F (density t L 12 ∘ d.physical) l r y
    let p := d.physical (F.sectionPath y u)
    let q := d.physical (y, s)
    |F.jacobian u y - 1| ≤ B ∧ ‖vector t L δ p - vector t L δ q‖ ≤ B ∧
      |speed t L δ p - speed t L δ q| ≤ B := by
  intro B p q
  let v := d.sectionVelocity (speed t L δ)
  let w := density t L 12 ∘ d.physical
  obtain ⟨cv, gv, _⟩ := flow c hl h hp hs d
  have cw := (continuous_density t L 12).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have dd : 2 * δ ≤ 1 := by linarith [Real.pi_le_four]
  have vel (p) : ‖v p‖ ≤ 1 := (velocity_norm t L hp d p).trans dd
  let A := kernelVariation * K
  have ha := mul_nonneg variation_nonneg hk
  have na : 0 ≤ A := ha
  have rate (p) : |transverseDerivative v p| ≤ 40 * A * w p := (gv p).trans_eq (by
    dsimp [A, w]; ring)
  let m := labelMass F w l r y
  have nm : 0 ≤ m := labelMass_nonneg F nw l r y
  have jac : |F.jacobian u y - 1| ≤ 40 * A * m :=
    path_distortion F cv vel cw nw (by positivity) rate anchor hu y
  have eq : B = 240 * A * m := by unfold B A m w; ring
  rw [eq]
  have est {a : UnitSquare → ℝ} {b : ℝ} (bound : ∀ q, |a q| ≤ b) (small : b ≤ 1)
      (grad : ∀ p, ‖fderiv ℝ (average t L a) p‖ ≤ 40 * A * density t L 12 p) :
      |average t L a p - average t L a q| ≤ 120 * A * m := by
    let g := average t L a ∘ d.physical
    have cf : ContDiff ℝ 1 (average t L a) := (average_regular t L bound).of_le (by simp)
    have cg : ContDiff ℝ 1 g := cf.comp d.physical.toContinuousLinearEquiv.contDiff
    have cap (z) := (average_bound t L bound z).trans small
    have step (z) : ‖fderiv ℝ g z‖ + |transverseDerivative v z| ≤ 80 * A * w z := by
      have a' : ‖fderiv ℝ g z‖ ≤ 40 * A * w z :=
        (d.norm_fderiv_physical cf.differentiable_one z).trans_le (grad _)
      linarith only [a', rate z]
    have j : |average t L a p * F.jacobian u y - average t L a q| ≤ 80 * A * m :=
      path_variation F cv vel cg cw nw (by positivity) (fun z => cap _) step anchor hu y
    have k : |average t L a p * (F.jacobian u y - 1)| ≤ 40 * A * m := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cap _)).trans jac
    rw [show average t L a p - average t L a q = average t L a p * F.jacobian u y -
      average t L a q - average t L a p * (F.jacobian u y - 1) by ring]
    exact (abs_sub ..).trans ((add_le_add j k).trans_eq (by ring))
  have diff (z) : kernelVariation * (9 * (K * density t L 12 z)) ≤
      40 * A * density t L 12 z := by
    unfold A
    linarith only [mul_nonneg ha (show 0 ≤ density t L 12 z from ENNReal.toReal_nonneg)]
  have x := est (abs_signedCap_le hp.le) (by linarith) fun z =>
    (gradients c hl h hp hs z).1.trans (diff z)
  have b := est (cross_bound hp hs) (by linarith) fun z =>
    (gradients c hl h hp hs z).2.1.trans (diff z)
  have a := est (abs_slopeWeight_le hp) dd fun z =>
    (gradients c hl h hp hs z).2.2.trans_eq (by dsimp [A]; ring)
  refine ⟨by linarith only [jac, mul_nonneg na nm], ?_, ?_⟩
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    exact (add_le_add x b).trans (by linarith only [mul_nonneg na nm])
  · unfold speed
    linarith only [a, mul_nonneg na nm]

end SquarePacking.SquareCovering.Sharp
