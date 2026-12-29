module

public import SquarePacking.Deficiency.WallShift.Lower
public import SquarePacking.Deficiency.WallShift.Gain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One weighted gain on the same retained pairs

Use the rise of the secant before integrating along the span. This
dominates the positive part of the real gain difference and is exactly
the quantity bounded by the weighted secant estimate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

open Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ l y t : ℝ} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) l}

private theorem integrable_cost {X : ℝ → ℝ} (c : Continuous X)
    (small : ∀ x ∈ Icc y t, X x ∈ Icc 0 (1 / 2)) :
    IntegrableOn (fun x => (Real.cos (X x))⁻¹ - 1) (Icc y t) := by
  have nz (x) (hx : x ∈ Icc y t) : Real.cos (X x) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    exact ⟨by linarith [(small x hx).1, Real.pi_gt_three],
      by linarith [(small x hx).2, Real.pi_gt_three]⟩
  exact (((Real.continuous_cos.comp c).continuousOn.inv₀ nz).sub
    continuousOn_const).integrableOn_Icc

/-- Apply the W4 test on just the two-large-tilt part of the
weighted comparison. It suffices to check the upper cutoff on the
retained pairs, even if either tilt vanishes elsewhere. -/
theorem joint_bound {X Y : Point → ℝ} {I G : Set ℝ} {b H : ℝ} {cost : ℝ≥0∞}
    (mx : Measurable X) (my : Measurable Y) (mi : MeasurableSet I) (mg : MeasurableSet G)
    (nb : 0 ≤ b) (top : ∀ z ∈ G, ∀ t ∈ I, X (t, z) ≤ H ∧ Y (t, z) ≤ H)
    (test : ∀ A : Set Point, MeasurableSet A →
      (∀ z ∈ A, z.1 ∈ I ∧ z.2 ∈ G ∧ X z ∈ Icc b H ∧ Y z ∈ Icc b H) →
      (∫⁻ z in A, ENNReal.ofReal |Y z - X z|) ≤ cost) :
    pairMass I G X Y (jointPart b) ≤ cost := by
  have m : MeasurableSet (jointSet b X Y) :=
    (measurableSet_le measurable_const mx).inter (measurableSet_le measurable_const my)
  rw [pairMass, joint_set_integral mx my, pathMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod, Measure.restrict_restrict m]
  apply test _ (m.inter (mi.prod mg))
  intro z hz
  obtain ⟨⟨low, high⟩, time, keep⟩ := hz
  obtain ⟨x, y⟩ := top _ keep _ time
  exact ⟨time, keep, ⟨low, x⟩, ⟨by linarith, y⟩⟩

/-- Two finite bounds on one weighted gain. Here p is the positive
target, H the tilt cutoff, b the small-angle threshold and D the scale
in the weight. The error input is the left side of gain_shift. -/
theorem gain_comparison (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (y t h : ℝ)
    {G : Set ℝ} (mg : MeasurableSet G) {M : ℝ → ℝ} (mm : Measurable M)
    {p D b H : ℝ} (pp : 0 < p) (sp : p ≤ 1 / 8) (pd : 0 < D)
    (nb : 0 ≤ b) (nh : 0 ≤ H) (sh : H ≤ 1 / 2)
    {P : Point → ℝ} {loss : ℝ≥0∞} (nm : ∀ z ∈ G, 0 ≤ M z) :
    let I := Icc y t
    let X := magnitude tile δ (across d) ∘ flight F y id
    let Y := magnitude tile δ (across d) ∘ flight F y (fun z => z + h)
    let Q := gain F y t
    let R := iterated I G (fun z => ENNReal.ofReal (weight D (M z.2)) *
      ENNReal.ofReal (rise (X z) (Y z)))
    (∀ z ∈ G, ∀ x ∈ I, P (x, z) ≤ M z ∧ X (x, z) ∈ Icc 0 H ∧ Y (x, z) ∈ Icc 0 H) →
    (∫⁻ z in G, ENNReal.ofReal (4 * integerDistance (Q (z + h) - Q z - p))) ≤ loss →
    ENNReal.ofReal p * volume G ≤
      ENNReal.ofReal (p / D) * (∫⁻ z in G, ENNReal.ofReal (M z)) +
        (R + (ENNReal.ofReal (1 / 4) * loss +
          ENNReal.ofReal (4 * p * H) * pairMass I G X Y Spans.difference)) ∧
    R ≤ ENNReal.ofReal (D / 8 + b / 2) * pairMass I G X Y (jumpPart b) +
      (ENNReal.ofReal (2 * b + 2 * H ^ 3) * pairMass I G X Y Spans.difference +
        ENNReal.ofReal H * (pairMass I G X Y (jointPart b) +
          iterated I G (fun z => ENNReal.ofReal |Y z - P z|))) := by
  intro I X Y Q R data fee
  obtain ⟨_, _, flow⟩ := packing_flow
  have hv := (flow _ hd hp hs d).1
  have c : Continuous (magnitude tile δ (across d)) :=
    ((field_regular hd hp hs).1.comp (across d).physical.continuous).norm
  have mx : Measurable X := c.measurable.comp (flight_measurable hv measurable_id)
  have my : Measurable Y :=
    c.measurable.comp (flight_measurable hv (measurable_id'.add_const h))
  refine ⟨?_, secant_total (M := M) (P := P) mx my pd nb sh
    (fun z hz x hx => ⟨nm z hz, data z hz x hx⟩) measurableSet_Icc mg⟩
  have cont (z : ℝ) : Continuous (fun x => magnitude tile δ (across d) (x, move F y x z)) :=
    c.comp (continuous_id'.prodMk (F.continuous_trajectory _))
  have eq (z : ℝ) :
      Q z = ∫ x in I, (Real.cos (magnitude tile δ (across d) (x, move F y x z)))⁻¹ - 1 := by
    simp only [cross_magnitude]
    rfl
  have low := weighted_lower (V := fun z => Q (z + h) - Q z) mx my mm
    (show MeasurableSet I from measurableSet_Icc) mg pd pp sp nh sh nm
    (fun z hz x hx => (data z hz x hx).2) (by
      intro z hz
      refine ⟨integrable_cost (cont z) ?_, integrable_cost (cont (z + h)) ?_, ?_⟩
      · exact fun x hx => Icc_subset_Icc le_rfl sh (data z hz x hx).2.1
      · exact fun x hx => Icc_subset_Icc le_rfl sh (data z hz x hx).2.2
      rw [eq, eq]
      rfl)
  exact low.trans (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (mul_le_mul_right fee _) le_rfl)))

end SquarePacking.Deficiency.WallShift
