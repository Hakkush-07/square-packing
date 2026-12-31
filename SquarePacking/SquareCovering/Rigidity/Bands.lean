module

public import SquarePacking.SquareCovering.Rigidity.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing tilt bands at the critical scale without a logarithmic loss -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {L B u K : ℝ}

/-- The band with upper endpoint `u`. Half-open bands avoid charging
the same pixel twice when a sample lies on a dyadic cut. -/
def band (t : Fin n → UnitSquare) (L u : ℝ) :=
  rect L L ∩ meshTilt t L ⁻¹' Ioc (u / 2) u

theorem measurable_band (t : Fin n → UnitSquare) (L u : ℝ) :
    MeasurableSet (band t L u) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    ((measurable_meshTilt t L) measurableSet_Ioc)

/-- The analytic estimate needed for one band. `A` is a positive upper
bound for the excess, so the estimate can also be used at zero excess. -/
def BandEstimate (K u₀ : ℝ) : Prop :=
  ∀ {n : ℕ} {t : Fin n → UnitSquare} {L A u : ℝ},
    1 ≤ L → Covers t (rect L L) → 1 ≤ A → (n : ℝ) - L ^ 2 ≤ A → 0 < u → u ≤ u₀ →
    u ^ 2 * volume.real (band t L u) ≤ K * (A + A ^ 2 * √u + A ^ 3 * u ^ 2)

private theorem finite_rect (hl : 0 ≤ L) : volume (rect L L) ≠ ⊤ := by
  rw [Packing.volume_rect hl]
  exact ENNReal.ofReal_ne_top

theorem integrable_cut (t : Fin n → UnitSquare) (hl : 0 ≤ L) (u : ℝ) :
    IntegrableOn (fun p => truncated u (meshTilt t L p)) (rect L L) := by
  have hi : IntegrableOn (fun p => meshTilt t L p ^ 2) (rect L L) :=
    (integrableOn_const (C := (1 : ℝ)) (finite_rect hl)).mono'
      ((measurable_meshTilt t L).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (meshTilt_range t L p).1 (meshTilt_range t L p).2)
  exact hi.indicator (measurableSet_le (measurable_meshTilt t L) measurable_const)

theorem tiny (t : Fin n → UnitSquare) (hl : 0 ≤ L) (u : ℝ) :
    energy t L u ≤ L ^ 2 * u ^ 2 := by
  have bound := setIntegral_mono_on (integrable_cut t hl u)
    (integrableOn_const (C := u ^ 2) (finite_rect hl))
    (measurableSet_Icc.prod measurableSet_Icc) (by
      intro p _
      unfold truncated
      split
      next e => exact pow_le_pow_left₀ (meshTilt_range t L p).1 e _
      exact sq_nonneg _)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Packing.volume_rect hl,
    ENNReal.toReal_ofReal (mul_nonneg hl hl), ← sq] at bound
  exact bound

theorem energy_step (t : Fin n → UnitSquare) (hl : 0 ≤ L) (u : ℝ) :
    energy t L u ≤ energy t L (u / 2) + u ^ 2 * volume.real (band t L u) := by
  let D := meshTilt t L ⁻¹' Ioc (u / 2) u
  have m : MeasurableSet D := (measurable_meshTilt t L) measurableSet_Ioc
  have i₁ := integrable_cut t hl (u / 2)
  have i₂ := (integrableOn_const (C := u ^ 2) (finite_rect hl)).indicator m
  unfold energy band
  rw [mul_comm (u ^ 2), ← smul_eq_mul, ← setIntegral_const, ← setIntegral_indicator m,
    ← integral_add i₁ i₂]
  apply integral_mono (integrable_cut t hl u) (i₁.add i₂)
  intro p
  simp only [Pi.add_apply]
  by_cases hp : meshTilt t L p ∈ Ioc (u / 2) u
  · rw [indicator_of_mem (show p ∈ D from hp)]
    unfold truncated
    rw [ite_eq_left hp.2, ite_eq_right (not_le.mpr hp.1), zero_add]
    exact pow_le_pow_left₀ (meshTilt_range t L p).1 hp.2 _
  rw [indicator_of_notMem (show p ∉ D from hp), add_zero]
  by_cases le : meshTilt t L p ≤ u
  · have small : meshTilt t L p ≤ u / 2 := le_of_not_gt fun e => hp ⟨e, le⟩
    simp [truncated, le, small]
  · rw [truncated, ite_eq_right le]
    exact truncated_nonneg _ _

private theorem normalize (hb : 1 ≤ B) (hu : 0 < u)
    (lo : 1 ≤ u * B ^ 6) (hi : u * B ^ 2 ≤ 1) :
    B ^ 3 + (B ^ 3) ^ 2 * √u + (B ^ 3) ^ 3 * u ^ 2 ≤ 3 * B ^ 6 * √u := by
  have b := zero_lt_one.trans_le hb
  have low : 1 ≤ B ^ 3 * √u := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hu.le]
    linarith only [lo]
  have high : B * √u ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hu.le]
    linarith only [hi]
  have third : (B ^ 3) ^ 3 * u ^ 2 ≤ B ^ 6 * √u := by
    calc
      _ = B ^ 6 * √u * (B * √u) ^ 3 := by
        rw [show u ^ 2 = (√u) ^ 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hu.le]]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) high)
  linarith only [third, mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ B ^ 3)]

/-- Sum down to a freely chosen bottom scale. Below this level the
area bound suffices. Above it, the costs are geometric in the square
root of the angle. -/
theorem geometric_energy (t : Fin n → UnitSquare) (hl : 0 ≤ L) (hb : 1 ≤ B)
    {T : ℝ} (ht : 0 < T) (side : L ≤ T * B ^ 2) (hk : 0 ≤ K)
    (bound : ∀ u : ℝ, 1 < u * T → u * B ^ 2 ≤ 1 →
      u ^ 2 * volume.real (band t L u) ≤ K * B ^ 6 * √u)
    (hu : 0 < u) (hi : u * B ^ 2 ≤ 1) :
    energy t L u ≤ B ^ 4 + 4 * K * B ^ 6 * √u := by
  have b := zero_lt_one.trans_le hb
  have run (m : ℕ) (v : ℝ) (hv : 0 < v) (hi : v * B ^ 2 ≤ 1) (size : v * T ≤ m) :
      energy t L v ≤ B ^ 4 + 4 * K * B ^ 6 * √v := by
    induction m generalizing v with
    | zero =>
      rw [Nat.cast_zero] at size
      exact ((by positivity : 0 < v * T).not_ge size).elim
    | succ m ih =>
      rw [Nat.cast_succ] at size
      rcases le_or_gt (v * T) 1 with small | large
      · have low : L * v ≤ B ^ 2 := by
          linarith only [mul_le_mul_of_nonneg_right side hv.le,
            mul_le_mul_of_nonneg_right small (sq_nonneg B)]
        apply (tiny t hl v).trans
        linarith only [pow_le_pow_left₀ (mul_nonneg hl hv.le) low 2,
          show 0 ≤ 4 * K * B ^ 6 * √v by positivity]
      have hm : 1 ≤ (m : ℝ) := by
        have pos : 0 < (m : ℝ) := by linarith only [large, size]
        exact_mod_cast (show 1 ≤ m from Nat.one_le_iff_ne_zero.mpr (by simpa using pos.ne'))
      have half := ih (v / 2) (half_pos hv) (by linarith only [hi])
        (by linarith only [hm, size])
      have root : √(v / 2) ≤ 3 / 4 * √v := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hv.le]
        linarith only [hv]
      linarith only [energy_step t hl v, half, bound v large hi,
        mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ K * B ^ 6)]
  obtain ⟨m, hm⟩ := exists_nat_gt (u * T)
  exact run m u hu hi hm.le

/-- The longer range down to B⁻⁶ still costs no logarithm, since
B³ ≤ B⁶ √u throughout the summation. -/
theorem BandEstimate.small_energy {u₀ : ℝ} (h : BandEstimate K u₀) (hk : 0 < K)
    (hl : 1 ≤ L) (c : Covers t (rect L L)) (hb : 1 ≤ B) (he : (n : ℝ) - L ^ 2 ≤ B ^ 3)
    (side : L ≤ B ^ 8) (scale : 1 / B ^ 2 ≤ u₀) (hu : 0 < u) (hi : u * B ^ 2 ≤ 1) :
    energy t L u ≤ B ^ 4 + 4 * (K * 3) * B ^ 6 * √u := by
  have b := zero_lt_one.trans_le hb
  refine geometric_energy t (zero_le_one.trans hl) hb (T := B ^ 6) (by positivity)
    (by linarith only [side]) (by positivity) ?_ hu hi
  intro v lo high
  have pos := pos_of_mul_pos_left (zero_lt_one.trans lo) (by positivity : 0 ≤ B ^ 6)
  have small := ((le_div_iff₀ (by positivity : 0 < B ^ 2)).mpr high).trans scale
  apply (h hl c (one_le_pow₀ hb) he pos small).trans
  linarith only [mul_le_mul_of_nonneg_left (normalize hb pos lo.le high) hk.le]

/-- Only bands between `B⁻⁴` and `B⁻²` are needed when `L ≤ B⁶`.
Below this range area alone suffices. The remaining costs form a
geometric series in `√u`. -/
theorem sum_bands (t : Fin n → UnitSquare) (hl : 0 ≤ L) (hb : 1 ≤ B)
    (side : L ≤ B ^ 6) (hk : 0 ≤ K)
    (bound : ∀ u : ℝ, 1 < u * B ^ 4 → u * B ^ 2 ≤ 1 →
      u ^ 2 * volume.real (band t L u) ≤ K * B ^ 6 * √u) :
    energy t L (1 / B ^ 2) ≤ (1 + 4 * K) * B ^ 5 := by
  have b := zero_lt_one.trans_le hb
  have r := geometric_energy t hl hb (T := B ^ 4) (by positivity) (by linarith only [side])
    hk bound (u := 1 / B ^ 2) (by positivity) (by rw [div_mul_cancel₀ _ (by positivity)])
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq b.le] at r
  have eq : 4 * K * B ^ 6 * (1 / B) = 4 * K * B ^ 5 := by
    rw [← mul_div_assoc, div_eq_iff b.ne']
    ring
  rw [eq] at r
  linarith only [r, pow_le_pow_right₀ hb (by decide : 4 ≤ 5)]

theorem BandEstimate.critical_energy {u₀ : ℝ} (h : BandEstimate K u₀) (hk : 0 < K)
    (hl : 1 ≤ L) (c : Covers t (rect L L)) (hb : 1 ≤ B) (he : (n : ℝ) - L ^ 2 ≤ B ^ 3)
    (side : L ≤ B ^ 6) (scale : 1 / B ^ 2 ≤ u₀) :
    energy t L (1 / B ^ 2) ≤ (1 + 4 * (K * 3)) * B ^ 5 := by
  have b := zero_lt_one.trans_le hb
  refine sum_bands t (zero_le_one.trans hl) hb side (by positivity) ?_
  intro u lo hi
  have hu : 0 < u := pos_of_mul_pos_left (zero_lt_one.trans lo) (by positivity)
  have small := ((le_div_iff₀ (by positivity : 0 < B ^ 2)).mpr hi).trans scale
  apply (h hl c (one_le_pow₀ hb) he hu small).trans
  have low : 1 ≤ u * B ^ 6 := lo.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 4 ≤ 6)) hu.le)
  linarith only [mul_le_mul_of_nonneg_left (normalize hb hu low hi) hk.le]

end Rigidity

end SquarePacking.SquareCovering
