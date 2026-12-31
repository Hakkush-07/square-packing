module

public import SquarePacking.SquareCovering.Sharp.CommonRows
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One column, two launches and the absolute difference estimate (6.2) -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}

def travel (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a : ℝ) (Y : ℝ → ℝ) (z : Point) := pathTilt F a (Y z.2) z.1

/-- All arguments are in physical units. B bounds the error in signed spacing.
K controls the two tilts, whereas H controls the two changes of variables. -/
structure SpanSample (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (r : ℝ) (D : ℝ → ℝ) (ends : Bool → ℝ) (I : Finset ℤ)
    (a p H K W B : ℝ) (S : Set ℝ) (w : ℝ → ℝ) (J Δ T η A ε σ ρ : ℝ) : Prop where
  hp : 0 < δ
  hs : δ ≤ Real.pi / 8
  cv : ContDiff ℝ 1 (TransportDirection.horizontal.sectionVelocity (speed t L δ))
  reach : Icc (-10 : ℝ) (L + 10) ⊆ Icc s r
  ha : a ∈ Icc 0 L
  out : ∀ j, OuterEnd t L (ends j) j
  cost : TransportBound t L δ H .horizontal F r D
  nh : 0 ≤ H
  sh : H ≤ 1 / 2
  sk : K ≤ 1 / 2
  pp : 0 < p
  step : p ≤ J
  ph : 0 < η
  small : B ≤ p
  line : ChosenColumn (column t L δ a) w S L J Δ T η A ε σ
  ratio : RatioAt t L δ a p ρ S
  low : ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y →
    D (F.label (z, a)) ≤ H ∧ D (F.label (z, a)) ≤ K ∧
    (∃ i : ↥I, F.label (z, a) ∈ labels W i) ∧ ∀ j, EndMatch F a (ends j) j z
  spacing : ∀ y ∈ S, ∀ z, |z - y| = p → ∀ u ∈ Icc (-10) (L + 10),
    |(move F a u z - move F a u y) - (z - y)| ≤ B

namespace SpanSample

variable (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
    {U : Set ℝ} {Y : ℝ → ℝ}
include data

theorem launch (j : Bool) : LaunchMap (partner (column t L δ a) j p) S p :=
  launch_shift data.line one_pos data.ph data.line.measurable (Subset.refl _)
    (step_abs _ _ data.pp) data.step

theorem marginal (start : LaunchMap Y S p) (mi : MeasurableSet U)
    (sub : U ⊆ Icc (-10) (L + 10)) :
    (pathMeasure U S).map (flight F a Y) ≤ ENNReal.ofReal (1 + 4 * H) • volume :=
  sample_marginal data.cost data.cv (data.reach ((data.out true).sub data.ha left_mem_uIcc))
    data.nh data.sh start (fun y hy => (data.low y hy _ (start.step _ hy)).1) mi
    (sub.trans data.reach)

theorem area (start : LaunchMap Y S p) (mi : MeasurableSet U)
    (sub : U ⊆ Icc (-10) (L + 10)) {q : Point → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ z, q (flight F a Y z) ∂pathMeasure U S) ≤
      ENNReal.ofReal (1 + 4 * H) * ∫⁻ z, q z := by
  rw [← lintegral_map mq (flight_measurable data.cv start.measurable)]
  exact (lintegral_mono' (data.marginal start mi sub) le_rfl).trans_eq (lintegral_smul_measure ..)

theorem angle (start : LaunchMap Y S p) : Measurable (travel F a Y) :=
  (vector_continuous t L data.hp data.hs).norm.measurable.comp
    (flight_measurable data.cv start.measurable)

theorem peak (start : LaunchMap Y S p) {z : Point} (hz : z.2 ∈ S)
    (hv : z.1 ∈ Icc (-10) (L + 10)) : travel F a Y z ∈ Icc 0 K :=
  ⟨norm_nonneg _, (data.cost.angle _ _ (data.reach hv)).1.trans
    (data.low _ hz _ (start.step _ hz)).2.1⟩

theorem distance (j : Bool) {z : Point} (hy : z.2 ∈ S) (hv : z.1 ∈ Icc (-10) (L + 10)) :
    |(flight F a (partner (column t L δ a) j p) z).2 - (flight F a id z).2| ≤ 3 * p := by
  have d := partner_step (column t L δ a) j data.pp z.2
  have h := data.spacing _ hy _ d _ hv
  unfold flight
  dsimp only [id]
  have n := abs_le.mp d.le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1, n.1, data.small, data.pp],
    by linarith only [(abs_le.mp h).2, n.2, data.small, data.pp]⟩

theorem difference_cost (j : Bool) (mi : MeasurableSet U)
    (sub : U ⊆ Icc (-10) (L + 10)) {g : Point → ℝ≥0∞} (mg : Measurable g)
    (ctrl : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap)) :
    pairMass U S (travel F a id) (travel F a (partner (column t L δ a) j p)) difference ≤
      ENNReal.ofReal (18 * p) * ∫⁻ z, g z := by
  let q := fun z : Point => lineError (g ∘ Prod.swap) (3 * p) z.2 z.1
  have m : Measurable q := (line_measurable (mg.comp measurable_swap) _).comp measurable_swap
  have h := data.area (launch_id data.line.measurable p) mi sub m
  have nh := data.nh
  unfold q at h
  rw [cross_integral mg data.pp.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h
  apply le_trans _ (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (by nlinarith [data.sh, data.pp] : (1 + 4 * H) * (6 * p) ≤ 18 * p)) _))
  apply lintegral_mono_ae
  filter_upwards [path_mem mi data.line.measurable] with z hz
  exact (ctrl _ _ z.1).trans (in_line (data.distance j hz.2 (sub hz.1)))

end SpanSample

end SquarePacking.SquareCovering.Sharp
