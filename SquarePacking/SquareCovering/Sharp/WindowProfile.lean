module

public import SquarePacking.SquareCovering.Sharp.CoverSchedule
public import SquarePacking.WastedSpace.SharpWaste.Spans.MaterialLoss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section means, interpolation and exterior values for covering windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

/-- The two directions use the same real angular component. Only the vertical
windows have a nonzero reference slope. -/
def component (t : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection) :=
  signedTilt t L δ ∘ d.physical

theorem smooth_component (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ)
    (d : TransportDirection) : ContDiff ℝ 1 (component t L δ d) := by
  have h : ContDiff ℝ 1 (average t L (signedCap δ)) :=
    (average_regular t L (abs_signedCap_le hp.le)).of_le (by simp)
  exact h.comp d.physical.contDiff

theorem component_gradient :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ d : TransportDirection, ∀ p, ‖fderiv ℝ (component t L δ d) p‖ ≤
      C * density t L 200 (d.physical p) := by
  obtain ⟨K, pk, control⟩ := mass_control
  have nn := variation_nonneg
  refine ⟨9 * kernelVariation * K + 1, by positivity, ?_⟩
  intro n t L δ c hl hp hs d p
  have g := (gradients c hl (control hl c) hp hs (d.physical p)).1
  have h := (average_regular t L (abs_signedCap_le hp.le)).differentiable (by simp)
  change ‖fderiv ℝ (average t L (signedCap δ) ∘ d.physical) p‖ ≤ _
  have eq := (h (d.physical p)).hasFDerivAt.comp p
    d.physical.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [eq.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
    ENNReal.toReal_nonneg) fun u => ?_
  change ‖fderiv ℝ (average t L (signedCap δ)) (d.physical p) (d.physical u)‖ ≤ _
  apply ((fderiv ℝ (average t L (signedCap δ)) _).le_opNorm _).trans
  rw [d.physical.norm_map]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine g.trans ?_
  change kernelVariation * (9 * (K * density t L 12 (d.physical p))) ≤ _
  rw [show kernelVariation * (9 * (K * density t L 12 (d.physical p))) =
    9 * kernelVariation * K * density t L 12 (d.physical p) by ring]
  exact mul_le_mul (by linarith) (density_mono t L (by norm_num) _)
    ENNReal.toReal_nonneg (by positivity)

/-- The weight is already scaled to the physical section. The floor is
measured in units of integrated discrepancy, before division by M. -/
structure WindowProfile where
  w : ℝ → ℝ
  D : ℝ
  M : ℝ
  floor : ℝ
  work : Work

namespace WindowProfile

variable (Q : WindowProfile)

def mean (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a : ℝ) :=
  wallMean F a Q.w Q.D Q.M (component t L δ d)

def rawError (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a σ u : ℝ) :=
  |Q.mean F a u - σ|

def uncut (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a σ : ℝ) :=
  patched Q.work.centers (Q.rawError F a σ)

def value (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a σ K u : ℝ) :=
  comparison K σ (Q.floor / Q.M) (Q.uncut F a σ u)

def clipped (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (a u : ℝ) :=
  cut (Q.floor / Q.M) (Q.uncut F a 0 u)

structure Fits {v : Point → ℝ} (F : TransverseFlow v s) (a b l r : ℝ) : Prop where
  order : a ≤ b
  weight : SectionWeight Q.w Q.D Q.M
  room : ∀ u ∈ Icc l r, Q.D ≤ F.position u b - F.position u a
  nonneg : 0 ≤ Q.floor
  first : Q.work.first ∈ Icc l (l + 2)
  last : Q.work.last ∈ Icc (r - 3) r
  time : Q.work.first ≤ Q.work.last
  left : outside Q.work.centers Q.work.first
  right : outside Q.work.centers Q.work.last
  slabs : ∃ X B, Slabs X B Q.work.centers

variable {Q}

theorem Fits.sub {v : Point → ℝ} {G : TransverseFlow v s} (fit : Q.Fits G a b l r) :
    Icc Q.work.first Q.work.last ⊆ Icc l r := Icc_subset_Icc fit.first.1 fit.last.2

theorem Fits.continuous (fit : Q.Fits F a b l r) (hp : 0 < δ) (σ : ℝ) :
    Continuous (Q.uncut F a σ) := by
  obtain ⟨_, _, slabs⟩ := fit.slabs
  have cm : Continuous (Q.mean F a) :=
    continuous_wallMean _ _ fit.weight (smooth_component t L hp d).continuous
  exact continuous_patched slabs.separated (cm.sub continuous_const).abs

theorem mean_zero (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (out : u ≤ -1 ∨ L + 1 ≤ u) : Q.mean F a u = 0 := by
  have zero (x : ℝ) : component t L δ d (x, u) = 0 := by
    suffices vector t L δ (d.physical (x, u)) = 0 from congrArg Complex.re this
    apply (fields_zero t hp hs ?_).1
    intro y hy h
    have w := abs_lt.mp (disk_coord hy).1
    have v := abs_lt.mp (disk_coord hy).2
    cases d with
    | vertical =>
      change _ < y.2 - u ∧ y.2 - u < _ at v
      rcases out with h' | h' <;> linarith [h.2.1, h.2.2]
    | horizontal =>
      change _ < y.1 - u ∧ y.1 - u < _ at w
      rcases out with h' | h' <;> linarith [h.1.1, h.1.2]
  simp only [mean, wallMean, weightedMean, zero, mul_zero, integral_zero, zero_div]

theorem exterior (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (out : u ≤ -2 ∨ L + 2 ≤ u) : Q.uncut F a σ u = |0 - σ| := by
  have zero (v : ℝ) (lo : u - 1 / 4 ≤ v) (hi : v ≤ u + 1 / 4) :
      Q.rawError F a σ v = |0 - σ| := by
    have e : v ≤ -1 ∨ L + 1 ≤ v := out.imp (fun _ => by linarith) (fun _ => by linarith)
    rw [rawError, mean_zero hp hs e]
  unfold uncut patched
  split
  case isFalse => exact zero _ (by linarith) (by linarith)
  case isTrue h =>
    have h₁ := h.choose_spec.2.1
    have h₂ := h.choose_spec.2.2
    rw [interpolate, zero (h.choose - 1 / 8) (by linarith) (by linarith),
      zero (h.choose + 1 / 8) (by linarith) (by linarith)]
    ring

theorem value_zero (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (out : u ≤ -2 ∨ L + 2 ≤ u) {K : ℝ} (hk : 0 ≤ K) :
    Q.value F a σ K u = 0 := by
  rw [value, exterior hp hs out]
  exact le_antisymm ((comparison_upper ..).trans_eq abs_zero) (comparison_cap hk ..).1

end WindowProfile

end SquarePacking.SquareCovering.Sharp
