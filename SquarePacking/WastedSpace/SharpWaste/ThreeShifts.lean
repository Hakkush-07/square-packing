module

public import SquarePacking.WastedSpace.SharpWaste.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three translates detect a slope on half a section

Positive values of c minus twice the error cannot occur at two of
x, x+d, x+2d. This packing argument avoids counting winding numbers
or choosing an argument of the comparison constant.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem three_sum {a b c C : ℝ} (ha : a ≤ C) (hb : b ≤ C) (hc : c ≤ C)
    (ab : 0 < a → b ≤ 0) (bc : 0 < b → c ≤ 0) (ac : 0 < a → c ≤ 0) :
    a + b + c ≤ C := by
  rcases le_or_gt a 0 with h | h
  · rcases le_or_gt b 0 with k | k
    · linarith
    linarith [bc k]
  linarith [ab h, ac h]

private theorem three_integrals {r d C x : ℝ} (hd : 0 < d)
    (hd' : d ≤ r / 4) (hc : 0 ≤ C)
    {w : ℝ → ℝ} (iw : Integrable w)
    (outside : ∀ y ∉ Icc x (x + 2 * r), w y = 0)
    (upper : ∀ y, w y ≤ C)
    (sep : ∀ y, 0 < w y → w (y + d) ≤ 0 ∧ w (y + 2 * d) ≤ 0) :
    3 * (∫ y, w y) ≤ 5 * r / 2 * C := by
  let I := Icc (x - 2 * d) (x + 2 * r)
  have ix (t : ℝ) : Integrable (fun y => w (y + t)) :=
    (measurePreserving_add_right volume t).integrable_comp_of_integrable iw
  have ii : Integrable (I.indicator fun _ => C) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have cmp := integral_mono ((iw.add (ix d)).add (ix (2 * d))) ii (fun y => by
    change w y + w (y + d) + w (y + 2 * d) ≤ I.indicator (fun _ => C) y
    by_cases h : y ∈ I
    · rw [indicator_of_mem h]
      exact three_sum (upper y) (upper _) (upper _) (fun a => (sep y a).1)
        (fun b => by rw [show y + 2 * d = y + d + d by ring]; exact (sep _ b).1)
        (fun a => (sep y a).2)
    have miss (t : ℝ) (t₀ : 0 ≤ t) (t₁ : t ≤ 2 * d) : w (y + t) = 0 :=
      outside _ fun hy => h ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [indicator_of_notMem h, miss d hd.le (by linarith), miss (2 * d) (by linarith) le_rfl]
    simpa using (miss 0 le_rfl (by linarith)).le)
  rw [integral_add' (iw.add (ix d)) (ix (2 * d)), integral_add' iw (ix d),
    integral_add_right_eq_self, integral_add_right_eq_self, integral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)] at cmp
  linarith only [cmp, mul_le_mul_of_nonneg_right hd' hc]

/-- A short increment, including a negative one, has chord at least four times its size. -/
theorem small_increment {x t : ℝ} (ht : |t| ≤ 1 / 4) :
    4 * |t| ≤ ‖gridPhase (x + t) - gridPhase x‖ := by
  have zero : round t = 0 := round_eq_zero_iff.mpr
    ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have h := (boundaryPhaseDefect_bounds t).1
  rw [integerDistance, zero, Int.cast_zero, sub_zero] at h
  rw [add_comm x, gridPhase_add, ← sub_one_mul, norm_mul, norm_gridPhase, mul_one]
  exact h

/-- The subset may be disconnected and may depend on both heights. -/
theorem slope_on_half {x r d ω : ℝ} (hd : 0 < d) (hd' : d ≤ r / 4)
    (band : 2 * d * |ω| ≤ 1 / 4)
    {G : Set ℝ} (mg : MeasurableSet G) (sub : G ⊆ Icc x (x + 2 * r))
    (size : r ≤ volume.real G) (c : ℂ) :
    r * d * |ω| ≤ 3 * ∫ y in G, ‖gridPhase (y * ω) - c‖ := by
  let E := fun y => ‖gridPhase (y * ω) - c‖
  let C := 4 * d * |ω|
  have hc : 0 ≤ C := by unfold C; positivity
  let w := G.indicator fun y => C - 2 * E y
  have ce : Continuous E :=
    ((continuous_gridPhase.comp (continuous_id'.mul continuous_const)).sub continuous_const).norm
  have ie : IntegrableOn E G :=
    (ce.continuousOn.integrableOn_compact isCompact_Icc).mono_set sub
  have ic : IntegrableOn (fun _ => C) G :=
    (integrableOn_const measure_Icc_lt_top.ne).mono_set sub
  have iw : Integrable w := (ic.sub (ie.const_mul 2)).integrable_indicator mg
  have out (y : ℝ) (hy : y ∉ Icc x (x + 2 * r)) : w y = 0 :=
    indicator_of_notMem (mt (@sub y) hy) _
  have upper (y) : w y ≤ C := by
    unfold w
    by_cases h : y ∈ G
    · rw [indicator_of_mem h]
      exact sub_le_self _ (mul_nonneg (by norm_num) (norm_nonneg _))
    rwa [indicator_of_notMem h]
  have sep (y) (hy : 0 < w y) (t) (ht : d ≤ t) (ht' : t ≤ 2 * d) : w (y + t) ≤ 0 := by
    have h : y ∈ G := by
      by_contra hn
      simp [w, hn] at hy
    unfold w at hy
    rw [indicator_of_mem h] at hy
    by_cases g : y + t ∈ G
    · have pos := hd.trans_le ht
      have k : |t * ω| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos pos]
        exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans band
      have low := (small_increment (x := y * ω) k).trans
        (norm_sub_le_norm_sub_add_norm_sub _ c _)
      rw [← add_mul, norm_sub_rev c, abs_mul, abs_of_pos pos] at low
      unfold w
      rw [indicator_of_mem g]
      change 4 * (t * |ω|) ≤ E (y + t) + E y at low
      unfold C at *
      linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg ω)]
    exact (indicator_of_notMem g _).le
  have h := three_integrals hd hd' hc iw out upper (fun y hy =>
    ⟨sep y hy _ le_rfl (by linarith), sep y hy _ (by linarith) le_rfl⟩)
  unfold w at h
  rw [integral_indicator mg, integral_sub ic (ie.const_mul 2), setIntegral_const,
    smul_eq_mul, integral_const_mul] at h
  have sz := mul_le_mul_of_nonneg_right size hc
  unfold C E at *
  linarith only [h, sz]

end SquarePacking.WastedSpace.SharpWaste
