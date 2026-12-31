module

public import SquarePacking.SquareCovering.Sharp.OuterEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase gain up to the exterior with positive length on either span -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a b x u y H p J E T η A ε σ Δ ρ : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {S : Set ℝ} {w : ℝ → ℝ} {right : Bool}


def pathTilt (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a y v : ℝ) := ‖vector t L δ (v, move F a v y)‖

def pathGain (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a y v : ℝ) := (Real.cos (pathTilt F a y v))⁻¹ - 1

theorem OuterEnd.gain (out : OuterEnd t L b right) (ha : a ∈ Icc 0 L)
    (sub : Icc (-10 : ℝ) (L + 10) ⊆ Icc s r)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (sh : H ≤ 1)
    (cost : TransportBound t L δ H .horizontal F r D)
    (low : D (F.label (y, a)) ≤ H) (hb : EndMatch F a b right y) :
    IntegrableOn (pathGain F a y) (uIcc a b) ∧
    ‖physicalPhase t L .horizontal (a, y) - exteriorPhase L right *
      gridPhase (directed right (∫ v in uIcc a b, pathGain F a y v))‖ ≤ 2 * H := by
  let l := F.label (y, a)
  let q := source t L δ H .horizontal
  let g := fun v => q (F.position v l, v)
  have nh := (cost.nonneg _).trans low
  have c : Continuous g :=
    (source_continuous t L hp hs nh sh .horizontal).comp
      ((F.continuous_trajectory l).prodMk continuous_id')
  have eq : g =ᵐ[volume.restrict (uIcc a b)] pathGain F a y := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with v hv
    have lim := ((cost.angle l v (sub (out.sub ha hv))).1.trans low)
    unfold TransverseFlow.sectionPath at lim
    unfold g q source
    rw [min_eq_left lim]
    rfl
  refine ⟨c.integrableOn_Icc.congr eq, ?_⟩
  have diff : directed right (∫ v in uIcc a b, pathGain F a y v) =
      sourceIntegral F b q l - sourceIntegral F a q l := by
    rw [← integral_congr_ae eq, ← out.integral ha]
    exact (intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..)
      (c.intervalIntegrable ..)).symm
  have small := cost.phase l low a (sub (out.sub ha left_mem_uIcc))
    b (sub (out.sub ha right_mem_uIcc))
  change ‖fullPhase .horizontal (complete t L) (move F a b y, b) *
    gridPhase (sourceIntegral F b q l) - fullPhase .horizontal (complete t L)
      (F.position a (F.label (y, a)), a) * gridPhase (sourceIntegral F a q l)‖ ≤ D l at small
  unfold EndMatch at hb
  rw [hb, F.position_label (y, a), norm_sub_rev] at small
  rw [diff, ← mul_one ‖_‖, ← norm_gridPhase (sourceIntegral F a q l), ← norm_mul,
    sub_mul, mul_assoc, ← gridPhase_add, sub_add_cancel]
  exact small.trans (low.trans (by linarith))

end SquarePacking.SquareCovering.Sharp
