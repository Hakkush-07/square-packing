module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite obstruction using an auxiliary observation measure
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Analytic inputs at a single block size. Lengths are in units of w,
T = S/w, b is the block time and ε the observation time. The anchor
measure counts a fresh copy of the line for each block. This structure
puts no lower bound on its mass. -/
structure Observations (K b : ℝ) where
  T : ℝ
  positive : 0 < T
  ε : ℝ
  mesh_pos : 0 < ε
  fine : ε ≤ b ^ 3
  m : Mesh b T ε
  f : Balance
  blocks : b * f.n ≤ 2 * T
  start : f.value 0 ≤ b ^ 3 * T
  flow : f.Transition (b ^ 2)
  buffer : f.total f.buffer ≤ K *
    (b ^ 2 * (f.n + (m.jumps.card : ℝ)) + b * m.jumps.card + m.resetGain)
  drift : f.total f.drift ≤ K * (m.exceptional + b ^ 3 * T)
  ν : Measure (ℕ × ℝ)
  finite : IsFiniteMeasure ν
  μ : Measure Point
  prob : IsProbabilityMeasure μ
  a : ℕ × ℝ → Point → Entry
  c : ℕ × ℝ → Point → Entry
  S : Set Point
  measurable : MeasurableSet S
  mass : 1 / 16 ≤ μ.real S
  timed : ∀ᵐ x ∂ν, ∀ y ∈ S, Timed b (a x y) (c x y)
  tests :
    let d := fun x y => ‖(a x y).phase - (c x y).phase‖
    let e := fun x => S.indicator fun y => ‖(a x y).finalPhase b - (c x y).finalPhase b‖
    let paid := fun x => min (b ^ 2) (∫ y, d x y ∂μ)
    let error := fun x => ∫ y, e x y ∂μ
    (∀ᵐ x ∂ν, Integrable (d x) μ ∧ Integrable (e x) μ) ∧
    Integrable paid ν ∧ Integrable error ν ∧
    (∫ x, paid x ∂ν) ≤ f.total f.debit ∧ (∫ x, error x ∂ν) ≤ b ^ 3 * T

/-- Quantitative obstruction on a single finite history. The proportion
of tested expanding fronts must tend to zero with the block size if K
stays bounded. There is no estimate here of a gap between coefficients. -/
theorem swept_width {K b : ℝ} (pk : 1 ≤ K) (pb : 0 < b) (sb : b ≤ 1 / 16)
    (o : Observations K b) : o.ν.real univ ≤ 624 * K * b * o.T := by
  let := o.finite
  let := o.prob
  have se : o.ε ≤ 1 / 2 :=
    o.fine.trans ((pow_le_of_le_one pb.le (by linarith) (by decide : 3 ≠ 0)).trans
      (by linarith))
  have budget := phase_budget o.m o.f pb (by linarith) o.positive o.mesh_pos.le se o.fine
    pk o.blocks o.start o.flow o.buffer o.drift
  obtain ⟨i,j,k,paid,error⟩ := o.tests
  have cost := expansion_cost o.ν o.μ sb o.a o.c o.S o.measurable o.mass o.timed i j k
  have bound := cost.trans (add_le_add (paid.trans budget) error)
  have pt := o.positive
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pb)
  linarith only [bound,mul_le_mul_of_nonneg_right pk (show 0 ≤ b ^ 3 * o.T by positivity)]

/-- A sufficient sampling criterion using a measure on the starts.
The direct proof in `Gap.Strict` compares widths on the mesh itself.
This formulation needs one fine sample at each of arbitrarily small block sizes. -/
def SamplingHypothesis (r : ℝ) : Prop :=
  SharpSequence r → ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧
    ∀ h > (0 : ℝ), ∃ b : ℝ, 0 < b ∧ b ≤ h ∧
      ∃ o : Observations K b, c * o.T ≤ o.ν.real univ

/-- Observations with a uniform positive swept fraction would
contradict the finite obstruction. -/
theorem strict_of_sampling {r : ℝ} (hr : 0 < r) (hu : r < 1) (h : SamplingHypothesis r) :
    StrictGap r := by
  apply (strict_iff_no_sequence hr hu).mpr
  intro seq
  obtain ⟨K,c,pk,pc,test⟩ := h seq
  have kp : 0 < K := zero_lt_one.trans_le pk
  obtain ⟨b,pb,small,o,large⟩ := test (min (1 / 16) (c / (1248 * K))) (by positivity)
  obtain ⟨sb,hb⟩ := le_min_iff.mp small
  have a := le_of_mul_le_mul_right (large.trans (swept_width pk pb sb o)) o.positive
  linarith only [a,pc,(le_div_iff₀ (by positivity : 0 < 1248 * K)).mp hb]

end SquarePacking.WastedSpace.SharpWaste.Gap
