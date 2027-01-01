module

public import SquarePacking.Deficiency.Rectangle.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaged energy and usable sections on arbitrarily long strips

The same integrable envelope bounds the full energy on each path and
the horizontal defect at every time. Only the reference path needs a
small accumulated source. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

variable {m n : ℕ} {Q : Packing (Fin m) n n} {T : Transport Q} {y H e : ℝ}

/-- The left side of (6), with the norm of the smoothed tilt. -/
def tubeEnergy (T : Transport Q) (y H : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in labels y H, ENNReal.ofReal
    (∫ t in times n, ‖capField Q.pinwheelCompletion cap (t, T.path z t)‖ ^ 2)

private theorem averaged :
    ∃ C > (0 : ℝ), ∀ {m n : ℕ} {Q : Packing (Fin m) n n} {T : Transport Q} {y H e : ℝ},
      T.Good y H e → (∀ t ∈ times n, |T.source y t| ≤ e) →
      (∀ t ∈ times n, |T.path y t - y| ≤ H) → C * (H * e) < cap →
      tubeEnergy T y H ≤ ENNReal.ofReal (C * (H * e)) ∧
      SectionBound Q (y - 4 * H) (y + 4 * H) (C * (H * e)) := by
  obtain ⟨A, pa, src⟩ := source_envelope
  obtain ⟨B, pb, real⟩ := real_tube
  let K := 132 + 8 * A
  have pk : 0 < K := by unfold K; positivity
  refine ⟨B + 17 * K, by positivity, ?_⟩
  intro m n Q T y H e g anchor move tiny
  have ne := g.nonneg
  have nh : 0 ≤ H * e := mul_nonneg (by linarith [g.size]) ne
  have branch := real g (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity : 0 ≤ 17 * K)) nh) tiny)
  have bound := (g.integrated pk).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left pb.le) nh)
  have iw : IntegrableOn (fun z => K * (T.cost z + e)) (labels y H) :=
    (T.budget.integrable.integrableOn.add (integrableOn_const measure_Icc_lt_top.ne)).const_mul _
  constructor
  · apply le_trans _ (ENNReal.ofReal_le_ofReal bound)
    unfold labels at iw
    rw [ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ fun z =>
      mul_nonneg pk.le (add_nonneg (T.budget.nonneg z) ne))]
    apply setLIntegral_mono' measurableSet_Icc
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    apply (setIntegral_congr_fun measurableSet_Icc (show EqOn
      (fun t => ‖capField Q.pinwheelCompletion cap (t, T.path z t)‖ ^ 2)
      (fun t => |T.angle z t| ^ 2) (times n) from fun t ht =>
        congrArg (· ^ 2) (branch z hz t ht))).trans_le
    apply (path_energy T z).trans
    have s := src g anchor z hz _ (right_mem_Icc.mpr (duration n))
    unfold K
    linarith only [s, abs_nonneg (T.source z (n + 5)), ne, T.budget.nonneg z]
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro t ht
  have time : t ∈ times n := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have im : IntegrableOn (fun x => defect Q (t, x)) (T.F.position t '' labels y H) := by
    unfold labels
    rw [section_image]
    exact defect_on_line Q t _ _
  apply (setIntegral_mono_set im (ae_of_all _ fun z => defect_nn Q (t, z))
    (Filter.Eventually.of_forall (g.covers time (move t time)))).trans
  apply le_trans _ bound
  apply image_integral_loss T.F T.regular t measurableSet_Icc im iw
  intro z hz
  have nz := T.budget.nonneg z
  have cost : defect Q (t, T.path z t) ≤ (128 + 8 * A) * (T.cost z + e) := by
    by_cases low : T.cost z ≤ cap / 2
    · linarith only [Transport.defect_at (T := T) low (g.inside hz) time,
        src g anchor z hz t time, nz, ne]
    unfold cap at low
    exact (defect_cap Q _).trans (by
      linarith only [le_of_not_ge low, ne, mul_nonneg pa.le (add_nonneg nz ne)])
  have jac := (abs_le.mp (T.budget.jac z t time)).2
  change T.F.jacobian t z * defect Q (t, T.path z t) ≤ K * (T.cost z + e)
  unfold K
  linarith only [cost, mul_le_mul_of_nonneg_left (defect_cap Q (t, T.path z t)) nz,
    mul_le_mul_of_nonneg_right jac (defect_nn Q (t, T.path z t)), ne]

/-- One exceptional set for all uses of the strip, with no width in
the smallness conditions or in the bound on its measure. -/
theorem wide_strips :
    ∃ C ≥ (1 : ℝ), ∀ {m n : ℕ} (Q : Packing (Fin m) n n) {H e : ℝ},
      4 ≤ H → 0 < e → 48 * (C * (H * e)) ≤ 1 →
      16 * e * (C * Q.waste) ≤ 1 → C * Q.waste ≤ H →
      ∃ (T : Transport Q) (U : Set ℝ), MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (16 * H + C * Q.waste / e) ∧
        ∀ y ∈ Icc (0 : ℝ) n, y ∉ U →
          tubeEnergy T y H ≤ ENNReal.ofReal (C * (H * e)) ∧
          StripFlow.Estimates Q y H (C * (H * e)) e := by
  obtain ⟨A, pa, select⟩ := selection
  obtain ⟨B, pb, energy⟩ := averaged
  obtain ⟨J, pj, paths⟩ := path_bounds
  let C := 1 + A + B + J
  have large : 1 ≤ C := by unfold C; linarith
  refine ⟨C, large, ?_⟩
  intro m n Q H e h pe scale short small
  have ph : 0 < H := by linarith
  have bound := le_mul_of_one_le_left (mul_pos ph pe).le large
  have se : e ≤ 1 / 32 := by linarith [mul_le_mul_of_nonneg_right h pe.le]
  obtain ⟨T, U, mu, size, ok⟩ := select Q h pe se (by linarith)
  have nw := Q.waste_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨T, U, mu, size.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show A ≤ C by unfold C; linarith) nw) pe.le))), ?_⟩
  intro y hy out
  obtain ⟨g, den, holes⟩ := ok y hy out
  have inc := mul_le_mul_of_nonneg_right (show J ≤ C by unfold C; linarith) nw
  have move (t) (_ : t ∈ times n) := ((paths Q).1 T t y).trans (inc.trans small)
  have cost := (paths Q).2 _ (T.F.continuous_trajectory y) (-5) (n + 5)
  have anchor := anchor_source g (cost.trans inc) short
  have cmp := mul_le_mul_of_nonneg_right (show B ≤ C by unfold C; linarith) (mul_pos ph pe).le
  obtain ⟨tube, sec⟩ := energy g anchor move (by unfold cap; linarith only [cmp, scale])
  have low := (g.inside (left_mem_Icc.mpr (by linarith))).1
  have high := (g.inside (right_mem_Icc.mpr (by linarith))).2
  refine ⟨tube.trans (ENNReal.ofReal_le_ofReal cmp), by linarith, by linarith,
    sec.mono fun _ le => le.trans cmp, den.trans bound, holes.trans bound,
    T.path y, T.F.continuous_trajectory y, ?_, ?_⟩
  · intro t ht
    obtain ⟨l, u⟩ := abs_le.mp (move t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨by linarith, by linarith⟩
  have sub : Icc (0 : ℝ) n ⊆ times n := Icc_subset_Icc (by norm_num) (by linarith)
  exact (setIntegral_mono_set ((T.continuous_angle y).abs.pow 2).integrableOn_Icc
    (ae_of_all _ fun u => sq_nonneg |T.angle y u|) (Filter.Eventually.of_forall sub)).trans
      ((path_energy T y).trans (mul_le_mul_of_nonneg_left
        (anchor _ (right_mem_Icc.mpr (duration n))) zero_le_two))

end SquarePacking.Deficiency.Rectangle
