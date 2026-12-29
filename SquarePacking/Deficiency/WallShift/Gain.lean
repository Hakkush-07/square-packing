module

public import SquarePacking.Deficiency.WallShift.Scalar
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The real phase integral between sampled sections

At the first section the physical height is z. Both phases use the
same incoming label, even when the span begins inside the board. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

open Spans Charging
open scoped ComplexConjugate

variable {ι : Type} {tile : ι → UnitSquare} {δ l r y t u p B z : ℝ}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) l} {D : ℝ → ℝ}

def ratio (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) l)
    (y t z : ℝ) :=
  phaseSection tile d t (move F y t z) * conj (phaseSection tile d y z)

def gain (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) l)
    (y t z : ℝ) :=
  ∫ x in Icc y t, (Real.cos (magnitude tile δ d (move F y x z, x)))⁻¹ - 1

theorem ratio_unit (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) l)
    (y t z : ℝ) : ‖ratio F y t z‖ = 1 := by
  rw [ratio, norm_mul, RCLike.norm_conj, norm_phaseSection, norm_phaseSection, one_mul]

theorem ratio_measurable (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ))) (y t : ℝ) :
    Measurable (ratio F y t) := by
  have c : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label hv p).continuousAt
  have m : Measurable (move F y t) :=
    (F.continuous_position.comp (continuous_const.prodMk
      (c.comp (continuous_id'.prodMk continuous_const)))).measurable
  exact ((measurable_phaseSection hd d t).comp m).mul
    (continuous_star.measurable.comp (measurable_phaseSection hd d y))

private theorem ratio_step {A B C : ℂ} {v w : ℝ} (na : ‖A‖ = 1)
    (a : ‖A * gridPhase v - C‖ ≤ u) (b : ‖B * gridPhase w - C‖ ≤ u) :
    ‖B * conj A - gridPhase (-(w - v))‖ ≤ 2 * u := by
  rw [← mul_one ‖_ - _‖, ← na, ← norm_mul, sub_mul, mul_assoc B, Complex.conj_mul',
    na, Complex.ofReal_one, one_pow, mul_one, mul_comm _ A, ← mul_one ‖_ - _‖,
    ← norm_gridPhase w, ← norm_mul, sub_mul, mul_assoc A, ← gridPhase_add,
    show -(w - v) + w = v by ring]
  exact (norm_sub_le_norm_sub_add_norm_sub _ C _).trans
    (by rw [norm_sub_rev C]; linarith only [a, b])

theorem ratio_gain (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (budget : EntryBudget tile δ d F r D)
    (hy : y ∈ Icc l r) (ht : t ∈ Icc l r) (order : y ≤ t)
    (safe : Safe F D y p u B z) (small : u ≤ δ / 2)
    (real : ∀ x ∈ Icc y t, magnitude tile δ d (move F y x z, x) =
      |sectionAngle tile δ d (move F y x z, x)|) :
    ‖ratio F y t z - gridPhase (-gain F y t z)‖ ≤ 2 * u := by
  let q := windowSource tile δ d
  let a := F.label (z, y)
  let f := fun x => q (F.position x a, x)
  have c : Continuous f := (window_source_regular hd hp hs d).1.continuous.comp
    ((F.continuous_trajectory a).prodMk continuous_id')
  have eq : gain F y t z = phaseGain F y t z := by
    unfold phaseGain sourceIntegral
    rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..)
      (c.intervalIntegrable ..), intervalIntegral.integral_of_le order, gain,
      integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [real x (Ioc_subset_Icc_self hx), sectionAngle, abs_mul,
      show |-d.sign| = 1 by cases d <;> norm_num [TransportDirection.sign],
      one_mul, Real.cos_abs]
    rfl
  have low := budget.low a (safe.1.trans small)
  have first := (low y hy).2.2.2
  have last := (low t ht).2.2.2
  unfold pathResidual at first last
  rw [show F.position y a = z from F.position_label (z, y)] at first
  rw [eq]
  exact ratio_step (norm_phaseSection ..) (first.trans safe.1) (last.trans safe.1)

end SquarePacking.Deficiency.WallShift
