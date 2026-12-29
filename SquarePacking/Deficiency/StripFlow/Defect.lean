module

public import SquarePacking.Deficiency.StripFlow.Energy
public import SquarePacking.Deficiency.ColumnPitch.Cells
import SquarePacking.Fourier.DetectorMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A section estimate charged to the entering labels

Use a different comparison height in the source estimate for each
pair of labels. Its value is the sum of their two budgets. This keeps
the error integrable without a second exceptional set. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open ColumnPitch

variable {n k : ℕ} {P : Packing (Fin n) k k}

theorem defect_cap (P : Packing (Fin n) k k) (p : Point) : defect P p ≤ 4 := by
  have h : ‖character P.pinwheelCompletion .horizontal p - 1‖ ≤ 2 :=
    (norm_sub_le ..).trans_eq (by rw [norm_character, norm_one]; norm_num)
  unfold defect
  by_cases hit : ∃ i, p ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := hit
    rw [P.weightDensity_of_mem _ hi]
    linarith [(P.tile i).inclination_le, Real.pi_le_four]
  rw [P.weightDensity_of_outside _ (not_exists.mp hit)]
  linarith

theorem defect_on_line (P : Packing (Fin n) k k) (t a b : ℝ) :
    IntegrableOn (fun z => defect P (t, z)) (Icc a b) := by
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have m : Measurable (defect P) :=
    ((measurable_character hd .horizontal).sub measurable_const).norm.add
      (measurable_const.mul (P.measurable_weightDensity _))
  apply (integrableOn_const (C := (4 : ℝ)) measure_Icc_lt_top.ne).mono'
    (m.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (defect_nn P _)]
    exact defect_cap P _

namespace Transport

variable {T : Transport P} {z y H e t : ℝ}

theorem defect_at (hz : T.cost z ≤ cap / 2) (inside : z ∈ Icc 0 (k : ℝ)) (ht : t ∈ times k) :
    defect P (t, T.path z t) ≤ 3 * T.cost z + 8 * |T.source z t| := by
  obtain ⟨_, _, tile, err⟩ := T.budget.low z hz t ht
  unfold pathResidual at err
  rw [Spans.left_phase P (Nat.cast_nonneg _) .horizontal inside] at err
  have phase := chord_from_source (Q := 0) err
  rw [neg_zero, gridPhase_zero, sub_zero] at phase
  change ‖character P.pinwheelCompletion .horizontal (t, T.path z t) - 1‖ ≤
    T.cost z + 2 * Real.pi * |T.source z t| at phase
  have tilt : P.weightDensity (fun i => (P.tile i).inclination) (t, T.path z t) ≤ T.cost z := by
    by_cases hit : ∃ i, (t, T.path z t) ∈ (P.tile i).openTile
    · obtain ⟨i, hi⟩ := hit
      rw [P.weightDensity_of_mem _ hi]
      exact tile (.inl i) ((P.tile i).openTile_subset_closedTile hi)
    rw [P.weightDensity_of_outside _ (not_exists.mp hit)]
    exact T.budget.nonneg z
  unfold defect
  linarith only [phase, tilt,
    mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (T.source z t))]

theorem weighted_defect :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} {P : Packing (Fin n) k k} (T : Transport P)
      {y H e : ℝ}, T.Good y H e → 0 < e → 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1 →
      ∀ t ∈ times k, ∀ z ∈ Icc (y - 8 * H) (y + 8 * H),
        T.F.jacobian t z * defect P (t, T.path z t) ≤ C * (T.cost z + e) := by
  obtain ⟨A, pa, src⟩ := source_budget
  refine ⟨132 + 8 * A, by positivity, ?_⟩
  intro n k P T y H e g pe short t ht z hz
  have nz := T.budget.nonneg z
  have cost : defect P (t, T.path z t) ≤ (128 + 8 * A) * (T.cost z + e) := by
    by_cases low : T.cost z ≤ 1 / 32
    · have half : T.cost z + e ≤ cap / 2 := by unfold cap; linarith [g.tiny]
      have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h := src _ hd cap_pos cap_small .horizontal T.F T.budget hz g.middle ht ht
        (show 0 < T.cost z + e by positivity) half (le_add_of_nonneg_right pe.le)
        (g.center.trans (le_add_of_nonneg_left nz))
      rw [sub_self, abs_zero, zero_mul, add_zero] at h
      have osc : |T.source z t - T.source y t| ≤ A * (T.cost z + e) :=
        h.trans (mul_le_of_le_one_right (by positivity) (g.mass.trans g.small))
      have q := (abs_sub_abs_le_abs_sub ..).trans osc
      have goal := defect_at (T := T) (low.trans (by norm_num [cap])) (g.inside hz) ht
      linarith only [goal, q, g.source_bound short ht, nz, pe]
    exact (defect_cap P _).trans (by
      linarith only [le_of_not_ge low, pe, mul_nonneg pa.le (add_nonneg nz pe.le)])
  have jac := (abs_le.mp (T.budget.jac z t ht)).2
  linarith only [cost, mul_le_mul_of_nonneg_left (defect_cap P (t, T.path z t)) nz,
    mul_le_mul_of_nonneg_right jac (defect_nn P (t, T.path z t)), pe]

end Transport

end SquarePacking.Deficiency.StripFlow
