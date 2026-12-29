module

public import SquarePacking.Deficiency.StripFlow.Defect
public import SquarePacking.Deficiency.StripFlow.Travel
public import SquarePacking.Deficiency.ColumnPitch.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal phase control on a fixed strip

The label interval has radius 8H. Its image contains the full fixed
strip of radius 4H, including the two extra units on either side. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open ColumnPitch

namespace Transport

variable {n k : ℕ} {P : Packing (Fin n) k k} {T : Transport P} {H e y : ℝ}

theorem Good.covers (g : T.Good y H e) {t : ℝ} (ht : t ∈ times k)
    (move : |T.path y t - y| ≤ H) :
    buffer (y - 4 * H) (y + 4 * H) ⊆ T.F.position t '' Icc (y - 8 * H) (y + 8 * H) := by
  have sub := T.budget.covers T.regular ht (by linarith [g.size] : 0 < 8 * H) (a := y)
    (R := 4 * H + 2) (by
      change |T.path y t - y| + (4 * H + 2) + neighborhoodCost T.cost (8 * H) y ≤ _
      linarith [g.mass, g.small, g.size])
  exact (Icc_subset_Icc (by linarith) (by linarith)).trans sub

theorem Good.integrated (g : T.Good y H e) {C : ℝ} (pc : 0 < C) :
    (∫ z in Icc (y - 8 * H) (y + 8 * H), C * (T.cost z + e)) ≤ 17 * C * (H * e) := by
  have i : IntegrableOn (fun _ => e) (Icc (y - 8 * H) (y + 8 * H)) :=
    integrableOn_const measure_Icc_lt_top.ne
  rw [integral_const_mul, integral_add T.budget.integrable.integrableOn i, setIntegral_const,
    smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith [g.size])]
  have m := g.mass
  unfold neighborhoodCost at m
  linarith only [mul_le_mul_of_nonneg_left m pc.le]

theorem Good.trace (g : T.Good y H e) (short : 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1) :
    (∫ t in Icc (0 : ℝ) k, traceEnergy P cap (T.path y) t) ≤ 2 * e := by
  have sub : Icc (0 : ℝ) k ⊆ times k := Icc_subset_Icc (by norm_num) (by linarith)
  exact (setIntegral_mono_set ((T.continuous_angle y).abs.pow 2).integrableOn_Icc
    (ae_of_all _ fun u => sq_nonneg |T.angle y u|) (Filter.Eventually.of_forall sub)).trans
      (g.energy short)

theorem sections :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} {P : Packing (Fin n) k k} (T : Transport P)
      {y H e : ℝ}, T.Good y H e → 0 < e → 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1 →
      (∀ t ∈ times k, |T.path y t - y| ≤ H) →
      SectionBound P (y - 4 * H) (y + 4 * H) (C * (H * e)) := by
  obtain ⟨A, pa, bound⟩ := weighted_defect
  refine ⟨17 * A, by positivity, ?_⟩
  intro n k P T y H e g pe short move
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro t ht
  have time : t ∈ times k := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let I := Icc (y - 8 * H) (y + 8 * H)
  have im : IntegrableOn (fun x => defect P (t, x)) (T.F.position t '' I) := by
    unfold I
    rw [section_image]
    exact defect_on_line P t _ _
  have iw : IntegrableOn (fun z => A * (T.cost z + e)) I :=
    (T.budget.integrable.integrableOn.add (integrableOn_const measure_Icc_lt_top.ne)).const_mul _
  apply (setIntegral_mono_set im (ae_of_all _ fun z => defect_nn P (t, z))
    (Filter.Eventually.of_forall (g.covers time (move t time)))).trans
  exact (image_integral_loss T.F T.regular t measurableSet_Icc im iw
    (bound T g pe short t time)).trans (g.integrated pa)

end Transport

end SquarePacking.Deficiency.StripFlow
