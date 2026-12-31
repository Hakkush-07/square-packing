module

public import SquarePacking.SquareCovering.Sharp.WindowRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform inclination control from one section of a covering window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r a b : ℝ}
  {d : TransportDirection}

def sectionTilt (t : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection) (a b u : ℝ) :=
  ∫ x in Icc a b, ‖vector t L δ (d.physical (x, u))‖

theorem sectionTilt_nonneg (t : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection)
    (a b u : ℝ) : 0 ≤ sectionTilt t L δ d a b u :=
  integral_nonneg fun _ => norm_nonneg _

def angleFactor (K : ℝ) := 134 * kernelVariation * K + 18 * K

/-- The bound applies up to both walls and at both end times. It controls
every nearby tile, including a tile just touching the swept interval. -/
theorem window_angle (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (ab : a ≤ b) (time : l + 2 ≤ r) (anchor : s ∈ Icc l r)
    (wide : ∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b) :
    let B := Restart.swept F (density t L 200 ∘ d.physical) a b l r
    let H := 2 * sectionTilt t L δ d a b s + angleFactor K * B
    ∀ z ∈ sweptRegion F a b l r, ‖vector t L δ (d.physical z)‖ ≤ H ∧
      ∀ i, (disk (d.physical z) 4 ∩ (complete t L i).closedTile).Nonempty →
        min (complete t L i).inclination δ ≤ H := by
  intro B H z hz
  let w := density t L 200 ∘ d.physical
  let A := 9 * kernelVariation * K
  let J := 40 * kernelVariation * K
  have vv := variation_nonneg
  have na : 0 ≤ A := by unfold A; positivity
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b
    (anchor.1.trans anchor.2)
  have cv := (flow c hl h hp hs d).1
  have cw : Continuous w := (continuous_density t L 200).comp d.physical.continuous
  have vel (p) : ‖d.sectionVelocity (speed t L δ) p‖ ≤ 1 :=
    (velocity_norm t L hp d p).trans (by linarith [Real.pi_le_four])
  obtain ⟨U, _, size, near⟩ := window_mass t L d F vel ab time wide
  have cost (p) (mem : p ∈ sweptRegion F a b l r) :
      density t L 12 (d.physical p) ≤ B := (near p mem).le nb size
  have est {f : UnitSquare → ℝ} (bound : ∀ q, |f q| ≤ δ)
      (le : ∀ p, |average t L f p| ≤ ‖vector t L δ p‖)
      (gf : ∀ p, ‖fderiv ℝ (average t L f) p‖ ≤ kernelVariation * (9 * (K * density t L 12 p))) :
      |average t L f (d.physical z)| ≤ sectionTilt t L δ d a b s + (3 * A + J) * B := by
    have reg : ContDiff ℝ 1 (average t L f) := (average_regular t L bound).of_le (by simp)
    have grad (p) : ‖fderiv ℝ (average t L f) p‖ ≤ A * density t L 12 p :=
      (gf p).trans_eq (by unfold A; ring)
    apply (component_maximum F cv vel d anchor wide reg cw
      (fun p => (average_bound t L bound p).trans (by linarith [Real.pi_le_four]))
      (fun p => (grad _).trans (mul_le_mul_of_nonneg_left (density_mono t L (by norm_num) _) na))
      (window_rate c hl hk h hp hs d)
      (fun p mem => (grad _).trans (mul_le_mul_of_nonneg_left (cost p mem) na)) hz).trans
    apply add_le_add _ le_rfl
    have line : Continuous (fun x => d.physical (x, s)) :=
      d.physical.continuous.comp (continuous_id'.prodMk continuous_const)
    exact integral_mono (reg.continuous.comp line).abs.integrableOn_Icc
      ((vector_continuous t L hp hs).comp line).norm.integrableOn_Icc (fun _ => le _)
  have x := est (abs_signedCap_le hp.le) (fun p => Complex.abs_re_le_norm (vector t L δ p))
    fun p => (gradients c hl h hp hs p).1
  have y := est (cross_bound hp hs) (fun p => Complex.abs_im_le_norm (vector t L δ p))
    fun p => (gradients c hl h hp hs p).2.1
  have g := (Complex.norm_le_abs_re_add_abs_im (vector t L δ (d.physical z))).trans
    (add_le_add x y)
  unfold H angleFactor
  unfold A J at g
  refine ⟨by linarith only [g, mul_nonneg hk nb], ?_⟩
  intro i hi
  have e := (abs_le.mp (magnitude_error c hl h hp hs hi)).1
  linarith only [g, e, mul_le_mul_of_nonneg_left (cost z hz) hk]

end SquarePacking.SquareCovering.Sharp
