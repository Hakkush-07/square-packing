module

public import SquarePacking.SquareCovering.Sharp.TiltBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Summing fourfold bands to bound the high part of the first moment -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

def above (t : Fin n → UnitSquare) (L s : ℝ) :=
  {p | s ^ 2 ≤ ownerTilt t L p}.indicator (ownerTilt t L)

def shelf (L a : ℝ) := (rect L L).indicator (fun _ => a)

theorem shelf_integral (hl : 0 ≤ L) (a : ℝ) :
    Integrable (shelf L a) ∧ (∫ p, shelf L a p) = L ^ 2 * a := by
  have mr : MeasurableSet (rect L L) := measurableSet_Icc.prod measurableSet_Icc
  have eq := Packing.volume_rect (b := L) hl
  refine ⟨(integrableOn_const (by rw [eq]; exact ENNReal.ofReal_ne_top)).integrable_indicator mr,
    ?_⟩
  rw [shelf, integral_indicator mr, setIntegral_const, smul_eq_mul, measureReal_def, eq,
    ENNReal.toReal_ofReal (by positivity), sq]

theorem owner_integrable (t : Fin n → UnitSquare) (hl : 0 ≤ L) : Integrable (ownerTilt t L) := by
  apply (shelf_integral hl 1).1.mono' (owner_measurable t L).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (owner_nonneg ..), shelf]
  by_cases hit : p ∈ rect L L
  · rw [indicator_of_mem hit]
    exact inclination_le_one _
  rw [indicator_of_notMem hit, owner_off hit]

theorem above_integrable (t : Fin n → UnitSquare) (hl : 0 ≤ L) (s : ℝ) :
    Integrable (above t L s) :=
  (owner_integrable t hl).indicator (measurableSet_le measurable_const (owner_measurable t L))

theorem above_nonneg (t : Fin n → UnitSquare) (L s : ℝ) (p : Point) :
    0 ≤ above t L s p := indicator_nonneg (fun q _ => owner_nonneg t L q) _

private theorem high_step (hl : 0 ≤ L) (ps : 0 < s) {B W : ℝ} (pb : 0 < B)
    (band : volume {p | ownerTilt t L p ∈ Icc (s ^ 2) (4 * s ^ 2)} ≤
      ENNReal.ofReal (B * W ^ 2 / s ^ 3)) :
    (∫ p, above t L s p) ≤ 4 * B * W ^ 2 / s + ∫ p, above t L (2 * s) p := by
  let Z := {p | ownerTilt t L p ∈ Icc (s ^ 2) (4 * s ^ 2)}
  have mz : MeasurableSet Z := measurableSet_Icc.preimage (owner_measurable t L)
  have iz : Integrable (Z.indicator (fun _ => 4 * s ^ 2)) :=
    (integrableOn_const (band.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator mz
  apply (integral_mono (above_integrable t hl s) (iz.add (above_integrable t hl (2 * s)))
    (fun p => ?_)).trans
  · rw [integral_add' iz (above_integrable t hl _), integral_indicator mz, setIntegral_const,
      smul_eq_mul]
    apply add_le_add_left
    have cmp := ENNReal.toReal_mono ENNReal.ofReal_ne_top band
    rw [ENNReal.toReal_ofReal (by positivity)] at cmp
    exact (mul_le_mul_of_nonneg_right cmp (show 0 ≤ 4 * s ^ 2 by positivity)).trans_eq
      (by field_simp)
  · rw [Pi.add_apply, above]
    by_cases hi : s ^ 2 ≤ ownerTilt t L p
    · rw [indicator_of_mem (show p ∈ {x | s ^ 2 ≤ ownerTilt t L x} from hi)]
      by_cases up : ownerTilt t L p ≤ 4 * s ^ 2
      · rw [indicator_of_mem (show p ∈ Z from ⟨hi, up⟩)]
        exact up.trans (le_add_of_nonneg_right (above_nonneg ..))
      have ge : (2 * s) ^ 2 ≤ ownerTilt t L p := by linarith
      rw [show above t L (2 * s) p = ownerTilt t L p from indicator_of_mem ge _]
      exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by positivity) _)
    rw [indicator_of_notMem hi]
    exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (above_nonneg ..)

/-- The first moment above s² costs O(W² / s). -/
theorem high_moment :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L s W : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      (n - L ^ 2 : ℝ) ≤ W → 0 < s → 1 ≤ W * s →
      (∫ p, above t L s p) ≤ C * W ^ 2 / s := by
  obtain ⟨B, pb, band⟩ := tilt_band
  obtain ⟨P, pp, proj⟩ := projection
  let C := 16 * P ^ 2 + 8 * B
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C, pc, ?_⟩
  intro n t L s W c hl opt ew ps large
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have nw := ne.trans ew
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / 16 / s) (by norm_num : (1 : ℝ) < 2)
  have reach := (div_lt_iff₀ ps).mp hm
  clear hm
  induction m generalizing s with
  | zero =>
    have lo : 1 / 16 < s := by simpa using reach
    have ie : Integrable (fun p => envelope t p ^ 2) :=
      ((envelope_regular t).continuous.pow 2).integrable_of_hasCompactSupport
        (exists_compact_iff_hasCompactSupport.mp ⟨_, compact_box 0 (L + 68), fun p hp => by
          simp [envelope_support c opt p hp]⟩)
    have cmp : s ^ 2 * (∫ p, above t L s p) ≤ ∫ p, envelope t p ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono ((above_integrable t hl s).const_mul _) ie
      intro p
      change s ^ 2 * above t L s p ≤ envelope t p ^ 2
      by_cases hi : s ^ 2 ≤ ownerTilt t L p
      · rw [above, indicator_of_mem (show p ∈ {x | s ^ 2 ≤ ownerTilt t L x} from hi)]
        exact (mul_le_mul_of_nonneg_right hi (owner_nonneg ..)).trans
          ((sq _).symm.trans_le (pow_le_pow_left₀ (owner_nonneg ..) (owner_envelope c hl p) 2))
      rw [above, indicator_of_notMem (show p ∉ {x | s ^ 2 ≤ ownerTilt t L x} from hi), mul_zero]
      exact sq_nonneg _
    have b := (cmp.trans (proj c hl opt).1).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ew pp.le) 2)
    have le : P ^ 2 ≤ C * s := by
      apply le_trans _ (mul_le_mul_of_nonneg_left lo.le pc.le)
      unfold C
      linarith
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ps)
    exact b.trans ((by rw [mul_pow] : (P * W) ^ 2 ≤ P ^ 2 * W ^ 2).trans
      ((mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans_eq (by field_simp)))
  | succ m ih =>
    by_cases small : s ≤ 1 / 16
    · have next := ih (s := 2 * s) (by positivity) (by linarith only [large])
        (by rw [pow_succ, mul_assoc] at reach; exact reach)
      apply (high_step hl ps pb (band c hl opt ps small ew large)).trans
      apply le_trans (add_le_add le_rfl next)
      field_simp
      unfold C
      nlinarith [sq_nonneg P]
    exact ih ps large (lt_of_lt_of_le (lt_of_not_ge small)
      (le_mul_of_one_le_left ps.le (one_le_pow₀ (by norm_num))))

end SquarePacking.SquareCovering.Sharp
