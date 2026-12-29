module

public import SquarePacking.Deficiency.ColumnPitch.Column
public import SquarePacking.WastedSpace.SharpWaste.PackingFlow
public import SquarePacking.WastedSpace.SharpWaste.SignedError
import SquarePacking.WastedSpace.SharpWaste.Poincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vertical control on the central half of a column

Every square contributes a whole unit of chord on any of these lines.
Average the field error there and use the vertical derivative once to
reach any other height. No horizontal comparison or row chain is needed. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open WastedSpace.SharpWaste

variable {n k : ℕ} {P : Packing (Fin n) k k} {l u X x δ : ℝ}

def buffer (l u : ℝ) := Icc (l - 2) (u + 2)

def lineCost (P : Packing (Fin n) k k) (l u x : ℝ) :=
  ∫ y in buffer l u, windowDensity P.pinwheelCompletion (x, y)

theorem lineCost_nn (P : Packing (Fin n) k k) (l u x : ℝ) :
    0 ≤ lineCost P l u x := integral_nonneg fun _ => ENNReal.toReal_nonneg

private theorem low_point {i : Fin n}
    (band : (P.tile i).center.2 ∈ Icc (l - 1) (u + 1))
    (small : (P.tile i).inclination ≤ 1 / 16) (core : |x - (P.tile i).center.1| ≤ 3 / 8) :
    ∃ y ∈ buffer l u, (x, y) ∈ (P.tile i).openTile ∧
      wasteAt P.pinwheelCompletion (x, y) ≤ lineCost P l u x := by
  let I := unit (start (P.tile i) x)
  let w := fun y => windowDensity P.pinwheelCompletion (x, y)
  have sub : I ⊆ buffer l u := by
    intro y hy
    have h := (StripCover.center_bounds (core_inside small core hy)).2
    exact ⟨by linarith [(abs_lt.mp h).1, band.1], by linarith [(abs_lt.mp h).2, band.2]⟩
  have iw : IntegrableOn w (buffer l u) :=
    ((continuous_hole_charge _ 200).comp
      (continuous_const.prodMk continuous_id')).integrableOn_Icc
  have size : volume.real I = 1 := by simp [I, unit, Real.volume_real_Ioo]
  have fin : volume I ≠ ∞ := measure_Ioo_lt_top.ne
  obtain ⟨y, hy, ok⟩ := exists_le_setAverage ((measureReal_ne_zero_iff fin).mp
    (by rw [size]; norm_num)) fin (iw.mono_set sub)
  rw [setAverage_eq, size, inv_one, one_smul] at ok
  exact ⟨y, sub hy, core_inside small core hy, (wasteAt_le_windowDensity _ _).trans
    (ok.trans (setIntegral_mono_set iw (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall sub)))⟩

private theorem variation {A : ℝ} (pa : 0 < A) {f : Point → ℝ} (hf : ContDiff ℝ 1 f)
    (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ A * wasteAt P.pinwheelCompletion p)
    {z y : ℝ} (hz : z ∈ buffer l u) (hy : y ∈ buffer l u) :
    |f (x, z) - f (x, y)| ≤ A * lineCost P l u x := by
  have cs : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id'
  apply (segment_bound (v := (0, 1)) hf cs
    (fun t => (hasDerivAt_const t _).prodMk (hasDerivAt_id' t)) hz hy).trans
  have cw : Continuous (windowDensity P.pinwheelCompletion) := continuous_hole_charge _ 200
  rw [lineCost, ← integral_const_mul]
  apply setIntegral_mono_on ((continuous_directionalCost hf _).comp cs).integrableOn_Icc
    (((cw.comp cs).integrableOn_Icc).const_mul A) measurableSet_Icc
  intro t _
  have h := (fderiv ℝ f (x, t)).le_opNorm (0, 1)
  rw [show ‖((0, 1) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h
  exact h.trans ((grad _).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) pa.le))

def OnLines (P : Packing (Fin n) k k) (l u δ C : ℝ) : Prop :=
  ∀ i, (P.tile i).center.2 ∈ Icc (l - 1) (u + 1) →
    (P.tile i).inclination ≤ 1 / 16 → (P.tile i).inclination ≤ δ / 2 →
    ∀ x, |x - (P.tile i).center.1| ≤ 3 / 8 → ∀ y ∈ buffer l u,
    |(P.tile i).signedAngle - signedField P.pinwheelCompletion δ (x, y)| ≤ C * lineCost P l u x

theorem vertical_comparison :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k) {δ : ℝ},
      0 < δ → δ ≤ Real.pi / 8 → ∀ l u, OnLines P l u δ C := by
  obtain ⟨A, pa, grad⟩ := field_gradients
  obtain ⟨B, pb, err⟩ := exists_signedField_error
  refine ⟨B + A, by positivity, ?_⟩
  intro n k P δ pd sd l u i band small low x core y hy
  obtain ⟨z, hz, hit, bound⟩ := low_point band small core
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have est := err _ hd pd sd (.inl i) (x, z) ((P.tile i).openTile_subset_closedTile hit) low
  have cf : ContDiff ℝ 1 (signedField P.pinwheelCompletion δ) :=
    (contDiff_signedField _ hd pd).of_le (by simp)
  rw [add_mul]
  apply (abs_sub_le _ (signedField P.pinwheelCompletion δ (x, z)) _).trans
  rw [abs_sub_comm (P.tile i).signedAngle]
  exact add_le_add (est.trans (mul_le_mul_of_nonneg_left bound pb.le))
    (variation pa cf (fun p => (grad _ hd pd sd p).1) hz hy)

end SquarePacking.Deficiency.ColumnPitch
