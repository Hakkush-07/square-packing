module

public import SquarePacking.SquareCovering.Sharp.Active
public import SquarePacking.SquareCovering.Sharp.Derivative
public import SquarePacking.SquareCovering.Sharp.LocalEnergy
public import SquarePacking.WastedSpace.SharpWaste.PackingFlow
import Mathlib.Tactic.Linarith

/-! # Smooth straight sections and existence of the two flows -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ} {f : Point → ℝ}
  {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem vector_continuous (t : Fin n → UnitSquare) (L : ℝ)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) : Continuous (vector t L δ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((average_regular t L (abs_signedCap_le hp.le)).continuous.prodMk
      (average_regular t L (cross_bound hp hs)).continuous)

theorem fields_zero (t : Fin n → UnitSquare) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (off : ∀ x ∈ disk p (1 / 200), x ∉ rect L L) :
    vector t L δ p = 0 ∧ speed t L δ p = 0 := by
  let q : UnitSquare := ⟨0, 0⟩
  have e : q.signedAngle = 0 := by simp [q, UnitSquare.signedAngle, orientation]
  have a : q.inclination = 0 := by rw [← q.abs_signedAngle, e, abs_zero]
  have b : q.inclination ≤ Real.pi / 8 := by linarith
  have z : signedCap δ q = 0 := by
    rw [signedCap, ite_eq_left b, e, min_eq_left hp.le, max_eq_right (by linarith)]
  have w : crossCap δ q = 0 := ite_eq_left b
  have u : slopeWeight δ q = 0 := by
    rw [slopeWeight_eq hp hs (by linarith : q.inclination ≤ δ / 2), e, Real.tan_zero]
  unfold vector speed
  rw [average_zero _ z off, average_zero _ w off, average_zero _ u off]
  exact ⟨rfl, rfl⟩

/-- The same exceptional coordinates work for every cap and both directions.
Only sections on which the observed angle stays active are required. -/
theorem smooth_straight_energy {ε : ℝ} (pe : 0 < ε) :
    ∃ T ≥ (1 : ℝ), ∀ {L : ℝ}, 10 ^ 80 ≤ L → T ≤ (⌈L⌉₊ - L) * L ^ (5 / 8 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
      ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≠ ⊤ ∧ volume.real B ≤ ε * L ∧
        ∀ y ∈ Icc 0 L, y ∉ B → ∀ (d : TransportDirection) {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
          (∀ x ∈ Icc 0 L, ‖vector t L δ (d.physical (x, y))‖ ≤ δ / 4) →
          (2 - ε) * (⌈L⌉₊ - L) ≤ ∫ x in Icc 0 L, ‖vector t L δ (d.physical (x, y))‖ ^ 2 := by
  obtain ⟨K, hk, control⟩ := mass_control
  obtain ⟨T, ht, bound⟩ := local_straight_energy 12 (by positivity : 0 ≤ 144 * K) pe
  refine ⟨T, ht, fun {L} large far {t} c => ?_⟩
  have hl : 0 ≤ L := by linarith only [large]
  obtain ⟨B, mb, fb, vb, good⟩ := bound large far c
  refine ⟨B, mb, fb, vb, fun y hy ok d δ hp hs act => ?_⟩
  let X := fun x => d.physical (x, y)
  have sec : SectionBound t L X ((2 - ε) * (⌈L⌉₊ - L))
      (fun p => 144 * K * (localMass t L 12 p).toReal) := by
    cases d
    · exact (good y hy ok).1
    · exact (good y hy ok).2
  have cx : Continuous X := d.physical.continuous.comp (continuous_id.prodMk continuous_const)
  apply sec (fun x => ‖vector t L δ (X x)‖)
    ((((vector_continuous t L hp hs).comp cx).norm.pow 2).integrableOn_Icc)
  intro x hx
  obtain ⟨i, hi⟩ := c (X x) (by
    cases d
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩)
  have e := (active_comparison c hl (control hl c) hp hs
    (incident_near (i := .inl i) hi) (act x hx)).1
  change |‖vector t L δ (X x)‖ - (t i).inclination| ≤
    144 * (K * (localMass t L 12 (X x)).toReal) at e
  refine ⟨i, hi, ?_⟩
  dsimp only
  rw [abs_of_nonneg (norm_nonneg _), mul_assoc]
  linarith only [(abs_le.mp e).1]

theorem flow (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection) :
    let v := d.sectionVelocity (speed t L δ)
    ContDiff ℝ 1 v ∧
    (∀ p, |transverseDerivative v p| ≤ kernelVariation * (40 * f (d.physical p))) ∧
    ∀ s, Nonempty (TransverseFlow v s) := by
  intro v
  let u := speed t L δ
  have cf : ContDiff ℝ 1 u := (average_regular t L (abs_slopeWeight_le hp)).of_le (by simp)
  have cv : ContDiff ℝ 1 v := by
    cases d with
    | vertical => exact cf.neg
    | horizontal => exact cf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  refine ⟨cv, fun p => (section_derivative d cf p).trans
    (gradients c hl h hp hs (d.physical p)).2.2, ?_⟩
  let K : ℝ≥0 := ⟨kernelVariation * (2 * δ), mul_nonneg variation_nonneg (by positivity)⟩
  have lip : LipschitzWith K u := lipschitzWith_of_nnNorm_fderiv_le cf.differentiable_one
    fun p => average_derivative (b := 0) (abs_slopeWeight_le hp) (by positivity : 0 ≤ 2 * δ)
      fun x _ => by rw [sub_zero]; exact abs_slopeWeight_le hp _
  have vel : ∀ p, ‖v p‖ ≤ (⟨2 * δ, by positivity⟩ : ℝ≥0) := by
    intro p
    have e := speed_bound t L hp (d.physical p)
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using e
  intro s
  apply TransverseFlow.exists_of_bounded_lipschitz cv.continuous vel (K := K) _ s
  intro a
  apply LipschitzWith.of_dist_le_mul
  intro x y
  cases d with
  | vertical => simpa [v, TransportDirection.sectionVelocity] using lip.dist_le_mul (x, a) (y, a)
  | horizontal => simpa [v, TransportDirection.sectionVelocity] using lip.dist_le_mul (a, x) (a, y)

end SquarePacking.SquareCovering.Sharp
