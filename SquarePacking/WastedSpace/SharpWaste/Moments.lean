module

public import SquarePacking.WastedSpace.SharpWaste.ReferenceAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring the two square estimates to signed tile angles

A common bounded density controls the derivative and the error of
smoothing. The square of that error costs only its integral times
the uniform bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Transfer the mean estimates to any nonnegative error with a bounded additive cost. -/
theorem transfer_box_moments {z : Point} {r D : ℝ} (hr : 0 < r) {f w a : Point → ℝ}
    (hf : ContDiff ℝ 1 f) (hw : IntegrableOn w (box z r)) (bound : ∀ p, w p ≤ D)
    (grad : ∀ p ∈ box z r, ‖fderiv ℝ f p‖ ≤ w p)
    (ha : IntegrableOn a (box z r)) (ha₂ : IntegrableOn (fun p => a p ^ 2) (box z r))
    (hn : ∀ p, 0 ≤ a p)
    (approx : ∀ p ∈ box z r, a p ≤ w p + |f p - boxMean z r f|) :
    let K := ∫ p in box z r, w p
    (∫ p in box z r, a p) ≤ (1 + 4 * r) * K ∧
    (∫ p in box z r, a p ^ 2) ≤ 2 * D * K + 8 * K ^ 2 := by
  intro K
  let g := fun p => f p - boxMean z r f
  have hg : Continuous g := hf.continuous.sub continuous_const
  have ig := integrableOn_box hg.abs z r
  have ig₂ := integrableOn_box (hg.pow 2) z r
  have V := boxVariation_le hf hw grad
  obtain ⟨m₁, m₂⟩ := box_poincare z hr hf
  constructor
  · have cmp := setIntegral_mono_on ha (hw.add ig) (measurableSet_box z r) approx
    simp only [Pi.add_apply] at cmp
    rw [integral_add hw ig] at cmp
    exact (cmp.trans (add_le_add le_rfl (m₁.trans
      (mul_le_mul_of_nonneg_left V (by positivity))))).trans_eq (by unfold K; ring)
  · have pt (p) (hp : p ∈ box z r) :
        a p ^ 2 ≤ 2 * D * w p + 2 * (g p ^ 2) := by
      have base : a p ≤ w p + |g p| := approx p hp
      have h : 0 ≤ w p := (norm_nonneg _).trans (grad p hp)
      nlinarith only [pow_le_pow_left₀ (hn p) base 2, sq_nonneg (w p - |g p|),
        sq_abs (g p), mul_le_mul_of_nonneg_right (bound p) h]
    have cmp := setIntegral_mono_on ha₂ ((hw.const_mul (2 * D)).add (ig₂.const_mul 2))
      (measurableSet_box z r) pt
    simp only [Pi.add_apply] at cmp
    rw [integral_add (hw.const_mul (2 * D)) (ig₂.const_mul 2), integral_const_mul,
      integral_const_mul] at cmp
    have sq := m₂.trans (pow_le_pow_left₀ (boxVariation_nonneg ..) V 2)
    exact (cmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left sq
      (by norm_num : (0 : ℝ) ≤ 2)))).trans_eq (by unfold K; ring)

universe u

/-- The two moments on a square where the signed coordinate is valid.
The waste in this estimate is measured on the very same square. -/
theorem exists_angle_moments :
    ∃ C > (0 : ℝ), ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {r : ℝ}, 1 ≤ r → boxWaste tile z r ≤ 1 →
      (∀ i, (box z r ∩ (tile i).closedTile).Nonempty → (tile i).inclination ≤ Real.pi / 8) →
      let a := angleError tile (referenceAngle tile z r)
      (∫ p in box z r, a p) ≤ C * r * boxWaste tile z r ∧
      (∫ p in box z r, a p ^ 2) ≤ C * boxWaste tile z r := by
  obtain ⟨A, hA, bound⟩ := exists_angleAverage_bound.{u}
  let D := A * (diskArea 10).toReal
  let B := 2 * D * A + 8 * A ^ 2
  refine ⟨max (5 * A) B, lt_max_of_lt_left (by positivity), ?_⟩
  intro ι tile hd z r hr low branch a
  let K := boxWaste tile z r
  have hk : 0 ≤ K := boxWaste_nonneg tile z r
  have field := bound tile hd (-(Real.pi / 8)) reference_offset_mem
  let β := referenceAngle tile z r
  have approx (p) (hp : p ∈ box z r) :
      a p ≤ A * wasteAt tile p + |referenceField tile p - β| := by
    by_cases h : ∃ i, p ∈ (tile i).openTile
    · obtain ⟨i, hi⟩ := h
      have hc := (tile i).openTile_subset_closedTile hi
      have est := (field p).2 i hc
      rw [angleWeight_signed _ (branch i ⟨p, hp, hc⟩), abs_sub_comm] at est
      change angleError tile β p ≤ _
      rw [angleError_of_mem hd β hi]
      exact (abs_sub_le _ (referenceField tile p) _).trans (add_le_add est le_rfl)
    · have zero : a p = 0 := tileField_of_outside tile _ (not_exists.mp h)
      rw [zero]
      exact add_nonneg (mul_nonneg hA.le (wasteAt_nonneg tile p)) (abs_nonneg _)
  obtain ⟨ia, ia₂⟩ := integrableOn_angleError hd β z r
  have m := transfer_box_moments (by linarith : 0 < r) (smooth_referenceField hd)
    ((integrableOn_wasteAt tile z r).const_mul A)
    (fun p => mul_le_mul_of_nonneg_left (wasteAt_le tile p) hA.le)
    (fun p _ => (field p).1) ia ia₂ (angleError_nonneg hd β) approx
  dsimp only at m
  rw [integral_const_mul] at m
  constructor
  · apply m.1.trans
    calc
      _ ≤ 5 * r * (A * K) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 * A * r * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hk
  · apply m.2.trans
    calc
      _ = 2 * D * A * K + 8 * A ^ 2 * K ^ 2 := by unfold D K boxWaste; ring
      _ ≤ 2 * D * A * K + 8 * A ^ 2 * K := by
        gcongr
        exact pow_le_of_le_one hk low (by decide)
      _ = B * K := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hk

end SquarePacking.WastedSpace.SharpWaste
