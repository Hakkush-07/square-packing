module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted perimeter estimates

The perimeter P is a step function. The remaining integral T is continuous,
with derivative -P off finitely many levels. Both tests use the same
integration by parts for J T. All integrals use the normalized tilt level.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.FiveUnits

/-- Integrate a lower bound for the rate at which the weighted tail decreases. -/
theorem weighted {T P J f : ℝ → ℝ} (start : T 0 ≤ 1) (finish : T 1 = 0)
    (init : J 0 = 1) (ac : AbsolutelyContinuousOnInterval (fun s => J s * T s) 0 1)
    (hi : IntervalIntegrable f volume 0 1)
    (step : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt T (-P s) s ∧
      ∃ j, HasDerivAt J j s ∧ f s + j * T s ≤ J s * P s) :
    (∫ s in (0 : ℝ)..1, f s) ≤ 1 := by
  have le : (∫ s in (0 : ℝ)..1, f s) ≤
      ∫ s in (0 : ℝ)..1, -deriv (fun v => J v * T v) s := by
    apply intervalIntegral.integral_mono_ae_restrict zero_le_one hi ac.intervalIntegrable_deriv.neg
    filter_upwards [step] with s hs
    obtain ⟨ht, j, hj, bound⟩ := hs
    change f s ≤ -deriv (J * T) s
    rw [(hj.mul ht).deriv]
    linarith
  rw [intervalIntegral.integral_neg, ac.integral_deriv_eq_sub, init, finish] at le
  linarith

/-- The same multiplier handles all five fractional ranges and the
near-integer test. The gap charge contributes b times the remaining tail. -/
def multiplier (η b s : ℝ) := 1 + b * (s - (η - b) * s ^ 2 / 2)

private theorem multiplier_step {η b s : ℝ} (hb : 0 ≤ b) (hle : b ≤ η)
    (he : η ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 - (η - b) * s ∧ 1 ≤ multiplier η b s ∧
      (1 - (η - b) * s) * (1 + η * s) ≤ multiplier η b s := by
  have h := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hle)
  have hp : 0 ≤ s - (η - b) * s ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h hs.1, mul_le_of_le_one_left hs.1
      (show η - b ≤ 1 by linarith)]
  unfold multiplier
  exact ⟨by linarith, le_add_of_nonneg_right (mul_nonneg hb hp), by
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ η - b / 2 by linarith)) (sq_nonneg s)]⟩

/-- Normalized tail, perimeter, height and energy for the triangular test. -/
structure LinearTest (A b C η : ℝ) where
  T : ℝ → ℝ
  P : ℝ → ℝ
  h : ℝ → ℝ
  e : ℝ → ℝ
  start : T 0 ≤ 1
  finish : T 1 = 0
  ac : AbsolutelyContinuousOnInterval (fun s => multiplier η b s * T s) 0 1
  ie : IntervalIntegrable e volume 0 1
  id : IntervalIntegrable (fun s => max 0 (h s - (A + b))) volume 0 1
  flux : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt T (-P s) s ∧ T s ≤ 1 ∧ 0 ≤ P s ∧ 0 ≤ e s ∧
      (A + b < h s → h s ≤ P s) ∧ A + b * T s ≤ (1 + η * s) * P s + C * e s

variable {A b C η : ℝ}

def LinearTest.excess (t : LinearTest A b C η) :=
  ∫ s in (0 : ℝ)..1, max 0 (t.h s - (A + b))

def LinearTest.energy (t : LinearTest A b C η) := ∫ s in (0 : ℝ)..1, t.e s

/-- A linear weight pays for every unit of excess above A + b.
Only the large values of h need to be bounded by the perimeter. -/
theorem linear_budget (t : LinearTest A b C η)
    (ha : 0 ≤ A) (hb : 0 ≤ b) (hle : b ≤ η) (he : η ≤ 1) (hc : 0 ≤ C) :
    A * (1 - (η - b) / 2) ≤ 1 - t.excess + C * t.energy := by
  unfold LinearTest.excess LinearTest.energy
  obtain ⟨T, P, h, e, start, finish, ac, ie, id, flux⟩ := t
  dsimp only
  let w := fun s : ℝ => 1 - (η - b)*s
  have cw : Continuous w := by unfold w; fun_prop
  have iw : IntervalIntegrable w volume 0 1 := cw.intervalIntegrable ..
  have ii := ((iw.const_mul A).add id).sub (ie.const_mul C)
  have aux := weighted (P := P) start finish (by simp [multiplier]) ac ii
  have bound := aux (by
    filter_upwards [flux, ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with s hf hs
    obtain ⟨ht, ht1, hp, en, high, cost⟩ := hf
    have hj : HasDerivAt (multiplier η b) (b * w s) s := by
      unfold multiplier w
      convert ((((hasDerivAt_id' s).sub (((hasDerivAt_id' s).pow 2).const_mul
        (η - b) |>.div_const 2)).const_mul b).const_add 1) using 1
      ring
    refine ⟨ht, _, hj, ?_⟩
    obtain ⟨hw, j1, jd⟩ := multiplier_step hb hle he hs
    let D := max 0 (h s - (A + b))
    have dn : 0 ≤ D := le_max_left ..
    have hη : 0 ≤ η * s := mul_nonneg (hb.trans hle) hs.1
    have rem : 0 ≤ P s - D ∧ A + b * T s ≤ (1 + η * s)*(P s - D) + C * e s := by
      by_cases hi : A + b < h s
      · have hd : D = h s - (A + b) := max_eq_right (sub_nonneg.mpr hi.le)
        have j := high hi
        have nonneg : 0 ≤ A + b := add_nonneg ha hb
        constructor
        · linarith
        · have pr : A + b ≤ P s - D := by linarith
          nlinarith only [pr, mul_nonneg hη (nonneg.trans pr), mul_nonneg hc en,
            mul_le_mul_of_nonneg_left ht1 hb]
      · have hd : D = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hi))
        simpa [hd] using And.intro hp cost
    change A * w s + D - C * e s + b * w s * T s ≤ multiplier η b s * P s
    have wl : w s ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hle) hs.1)
    change 0 ≤ w s at hw
    change w s * (1 + η * s) ≤ _ at jd
    linarith only [mul_le_mul_of_nonneg_left rem.2 hw, mul_le_mul_of_nonneg_right jd rem.1,
      mul_le_mul_of_nonneg_right wl (mul_nonneg hc en), mul_le_mul_of_nonneg_right j1 dn])
  rw [intervalIntegral.integral_sub ((iw.const_mul A).add id) (ie.const_mul C),
    intervalIntegral.integral_add (iw.const_mul A) id, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at bound
  have hw : (∫ s in (0 : ℝ)..1, w s) = 1 - (η - b)/2 := by
    unfold w
    have ix : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable ..
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ix.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp
    ring
  rw [hw] at bound
  linarith

/-- When the height exceeds the envelope, the surplus perimeter pays for
the difference of squares. The inequality on Y is tested on rational intervals. -/
theorem envelope {s C Y J U h M P B : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ C) (hy : 0 ≤ Y)
    (hj : 0 ≤ J) (hh : 0 ≤ h) (hu : s * h ≤ U)
    (test : C * Y * (U + s * M) ≤ J) (hp : h ≤ P) (hb : B ≤ J * P) (cap : B ≤ J * M) :
    B + C * (s * Y * h^2 - s * Y * M^2) ≤ J * P := by
  rcases le_total h M with le | le
  · linarith only [hb, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh le 2)
      (mul_nonneg hc (mul_nonneg hs hy))]
  have t : C * Y * (s * h + s * M) ≤ J :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hu _) (mul_nonneg hc hy)).trans test
  linarith only [cap, mul_le_mul_of_nonneg_right t (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_left hp hj]

/-- The signed test has a prescribed multiplier J, weight w, envelopes M and U
and positive kernel Y. Only T, P, h and e depend on the packing. -/
structure SignedTest (A b C : ℝ) (J w M U Y : ℝ → ℝ) where
  T : ℝ → ℝ
  P : ℝ → ℝ
  h : ℝ → ℝ
  e : ℝ → ℝ
  start : T 0 ≤ 1
  finish : T 1 = 0
  init : J 0 = 1
  ac : AbsolutelyContinuousOnInterval (fun s => J s * T s) 0 1
  iw : IntervalIntegrable w volume 0 1
  im : IntervalIntegrable (fun s => s * Y s * M s ^ 2) volume 0 1
  ih : IntervalIntegrable (fun s => s * Y s * h s ^ 2) volume 0 1
  ie : IntervalIntegrable (fun s => w s * e s) volume 0 1
  moment : (∫ s in (0 : ℝ)..1, w s * e s) ≤ ∫ s in (0 : ℝ)..1, s * Y s * h s ^ 2
  flux : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt T (-P s) s ∧ HasDerivAt J (b * w s) s ∧
      0 ≤ Y s ∧ 0 ≤ J s ∧ 0 ≤ h s ∧ s * h s ≤ U s ∧ h s ≤ P s ∧
      w s * (A + b * T s - C * e s) ≤ J s * P s ∧
      w s * (A + b * T s - C * e s) ≤ J s * M s

/-- A weighted test for the small-offset range. The moment estimate is
the integral of the energy of the low tiles, with its negative kernel discarded. -/
theorem signed_budget {J w M U Y : ℝ → ℝ} (t : SignedTest A b C J w M U Y) (hc : 0 ≤ C)
    (test : ∀ s ∈ Icc (0 : ℝ) 1, C * Y s * (U s + s * M s) ≤ J s) :
    A * (∫ s in (0 : ℝ)..1, w s) - C * (∫ s in (0 : ℝ)..1, s * Y s * M s ^ 2) ≤ 1 := by
  obtain ⟨T, P, h, e, start, finish, init, ac, iw, im, ih, ie, moment, flux⟩ := t
  have ix := ((iw.const_mul A).sub (im.const_mul C)).add ((ih.sub ie).const_mul C)
  have bound := weighted (P := P) start finish init ac ix (by
    filter_upwards [flux, ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with s hf hs
    obtain ⟨ht, hj, hy, j0, hh, hu, hp, cost, cap⟩ := hf
    refine ⟨ht, _, hj, ?_⟩
    linarith only [envelope hs.1 hc hy j0 hh hu (test s hs) hp cost cap])
  rw [intervalIntegral.integral_add ((iw.const_mul A).sub (im.const_mul C))
      ((ih.sub ie).const_mul C),
    intervalIntegral.integral_sub (iw.const_mul A) (im.const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ih ie] at bound
  linarith only [bound, mul_le_mul_of_nonneg_left moment hc]

end SquarePacking.Finite.FiveUnits
