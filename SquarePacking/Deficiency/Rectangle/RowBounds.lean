module

public import SquarePacking.Deficiency.Rectangle.BlockCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the same split on both parts of a horizontal line -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Ordered

namespace Wide

variable {m n k a h : ℕ} {Q : Packing (Fin m) n n}
  {s e T Z A d v q t p B K : ℝ} (b : WideBlock Q k a h s e T Z)
  (u : Fit h s e T Z A d v q t p)

include u

private theorem phase_loss :
    (∑ i ∈ Finset.range n, |(arc b (i + 1)).tilt| * (b.D.τ i + b.D.phaseError i)) ≤
      3 * d := by
  have g := arcs b u
  have point (i) (hi : i ∈ Finset.range n) :
      |(arc b (i + 1)).tilt| * (b.D.τ i + b.D.phaseError i) ≤
        (arc b (i + 1)).tilt ^ 2 + b.D.τ i ^ 2 + A * v * (b.D.phaseError i - b.D.τ i) := by
    have lt := Finset.mem_range.mp hi
    linarith only [sq_nonneg (|(arc b (i + 1)).tilt| - b.D.τ i),
      sq_abs (arc b (i + 1)).tilt,
      mul_le_mul_of_nonneg_right (g.tilt i lt) (sub_nonneg.mpr (b.bounds.phase i lt))]
  apply (Finset.sum_le_sum point).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have small := g.squares.trans g.tiny
  rw [energy, Nat.Ico_zero_eq_range] at small
  linarith only [small, b.bounds.angles.trans u.charge, u.pitch,
    mul_le_mul_of_nonneg_left b.bounds.pitch (mul_nonneg u.pa.le u.pv.le)]

theorem row {l z : ℕ} (le : k ≤ n) (lz : l ≤ z) (zn : z ≤ n)
    (miss : unitPeriod.real (missed (arc b) (Finset.Ico l z)) ≤ (2 * factor A q p + 3) * d)
    {y : ℝ} {D : ℝ → ℝ} (row : RowBound Q y d D) (hy : y ∈ rows a h)
    {δ ν : ℝ} (pd : 0 < δ) (sd : δ ≤ Real.pi / 8) (cap : A * v ≤ ν) (vd : ν ≤ δ)
    {f : ℝ → ℝ} (test : Test f B K) :
    (∫ x in (0 : ℝ)..1, f x) - (B * (2 * factor A q p + 9) + 8 * K) * d ≤
      rowTest Q δ ν y f l z := by
  have g := arcs b u
  have nb := test.bound_nonneg
  have nk := test.slope_nonneg
  have nd := u.nd
  have sub : Finset.Ico l z ⊆ Finset.range n := fun _ hi =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le zn)
  have sampleBound := g.read sub miss test
  have nm := b.L.margin_nn
  have sm : b.L.m ≤ d := by linarith only [b.margin, u.scale, nd]
  have half : b.L.m ≤ 1 / 2 := by linarith [u.sd]
  have nv := (mul_nonneg u.pa.le u.pv.le).trans cap
  have tr := transfer (b.physical.alignment (win b)) row hy (b.inside.trans le) nm half
    pd sd nv vd (fun i hi => (g.tilt i hi).trans cap) b.physical.nn lz zn test
  have loss : (∑ j ∈ Finset.range n,
      cellError (arc b) b.D.τ (b.L.err (win b)) b.D.phaseError B K j) ≤ B * d + K * (3 * d) := by
    unfold cellError
    simp_rw [mul_assoc K]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (errors b u) nb)
      (mul_le_mul_of_nonneg_left (phase_loss b u) nk)
  have h := tr.trans (add_le_add (add_le_add loss le_rfl) le_rfl)
  let w := sample (arc b) (Finset.Ico l z) f
  change (1 - 2 * b.L.m) * w ≤ _ at h
  change _ ≤ (1 + d) * w + _ + _ at sampleBound
  rcases le_total w B with low | high
  · linarith only [h, sampleBound, mul_le_mul_of_nonneg_left low nd.le,
      mul_le_mul_of_nonneg_left low nm, mul_le_mul_of_nonneg_right sm nb]
  have mean : (∫ x in (0 : ℝ)..1, f x) ≤ B := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_mono (μ := unitPeriod)
      (test.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrable_const _) test.bounded).trans_eq (mean_const _)
  have na := u.pa
  have nq := u.pq
  have pp := u.pp
  have pos : 0 < factor A q p := by unfold factor; positivity
  linarith only [mean, (mul_le_mul_of_nonneg_left high (by linarith : 0 ≤ 1 - 2 * b.L.m)).trans h,
    mul_le_mul_of_nonneg_right sm nb, mul_nonneg nb nd.le, mul_nonneg nk nd.le,
    mul_nonneg (mul_nonneg nb pos.le) nd.le]

omit u in
theorem block_cover :
    ∃ p > (0 : ℝ), ∀ {m n k a h : ℕ} {Q : Packing (Fin m) n n}
      {s e T Z A d E q t : ℝ} (_b : WideBlock Q k a h s e T Z),
      Fit h s e T Z A d (Tall.rate E) q t p → 0 < E → k ≤ n → Q.waste ≤ E →
      ShortOn Q (stripTiles Q a h) →
      ∃ j ≤ n, ∀ y ∈ rows a h, ∀ D, RowBound Q y d D →
        ∀ {δ ν : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → A * Tall.rate E ≤ ν → ν ≤ δ →
        ∀ {f : ℝ → ℝ} {B K : ℝ}, Test f B K →
        (∫ x in (0 : ℝ)..1, f x) - (B * (2 * factor A q p + 9) + 8 * K) * d ≤
          min (rowTest Q δ ν y f 0 j) (rowTest Q δ ν y f j n) := by
  obtain ⟨p, pp, peak⟩ := clipped_peak_on
  refine ⟨p, pp, ?_⟩
  intro m n k a h Q s e T Z A d E q t b u pe le waste short
  have found := peak short b.ph (b.inside.trans le) waste
    (b.physical.alignment (win b)).toColumns (cut_cost b u)
    u.nt u.tp (mul_pos pp u.pv) (by unfold Tall.rate; field_simp; exact le_rfl)
  obtain ⟨j, hj, lo, hi⟩ := split b u found
  refine ⟨j, hj, ?_⟩
  intro y hy D hr δ ν pd sd cap vd f B K test
  exact le_min (row b u le (Nat.zero_le _) hj lo hr hy pd sd cap vd test)
    (row b u le hj le_rfl hi hr hy pd sd cap vd test)

end Wide

end SquarePacking.Deficiency.Rectangle
