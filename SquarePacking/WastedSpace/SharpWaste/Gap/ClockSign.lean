module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One principal sign on the entire board
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}

/-- The same sign must be used everywhere, including on different cuts. -/
def PrincipalSign (P : Packing (Fin n) L L) (x a η : ℝ) (positive : Bool) :=
  ∀ i, |(P.tile i).inclination * x ^ 12 - a| ≤ a / 2 →
    |(P.tile i).signedAngle - directed positive (a / x ^ 12)| ≤ η / x ^ 12

theorem principal_sign {r η : ℝ} (hr : 0 < r) (hu : r < 1) (pe : 0 < η) :
    ∃ σ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    let L := (k : ℝ) + r
    ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
      P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
      ∃ positive, PrincipalSign P (rootScale L) (optimizer r) η positive := by
  let a := optimizer r
  let c := √(2 * a)
  have pa : 0 < a := optimizer_pos hu
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨σ,ps,run⟩ := three_orientation_sharp_tilts hr hu
    (lt_min pe (lt_min (half_pos pa) (half_pos pc)))
  refine ⟨σ,ps,?_⟩
  filter_upwards [run, (root_grows hr).eventually (eventually_ge_atTop 1),
    (root_grows hr).eventually (eventually_gt_atTop (3*a/c))] with k sharp hx big
  intro L n P three low
  obtain ⟨i,j,z,_,_,cover,u,m,h⟩ := sharp P three low
  let x := rootScale L
  have px : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 < L := by unfold L; positivity
  have wx : L ^ (1 / 5 : ℝ) = x ^ 6 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  rw [wx,← pow_mul] at u m
  rw [wx] at h
  have small : (P.tile i).inclination * x ^ 12 < a / 2 :=
    u.trans_le ((min_le_right ..).trans (min_le_left ..))
  have middle : |(P.tile j).inclination * x ^ 12 - a| ≤ η :=
    m.le.trans (min_le_left ..)
  have large : 3 * a / 2 < (P.tile z).inclination * x ^ 12 := by
    have u' := (abs_lt.mp (h.trans_le ((min_le_right ..).trans (min_le_right ..)))).1
    have s : c / 2 ≤ (P.tile z).inclination * x ^ 6 := by unfold c a at *; linarith
    have q := (div_lt_iff₀ pc).mp (big.trans_le (le_self_pow₀ hx (by decide : 6 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right s (show 0 ≤ x ^ 6 by positivity),
      show 3 * a < x ^ 6 * c from q]
  let b := decide (0 ≤ (P.tile j).signedAngle)
  refine ⟨b,?_⟩
  intro v hv
  rcases cover v with eq|eq|eq
  · rw [Chords.same_inclination eq] at hv
    linarith [(abs_le.mp hv).1]
  · have fit : |(P.tile j).inclination - a / x ^ 12| ≤ η / x ^ 12 := by
      rw [← mul_div_cancel_right₀ (P.tile j).inclination (by positivity : x ^ 12 ≠ 0),
        ← sub_div,abs_div,abs_of_pos (by positivity : 0 < x ^ 12)]
      exact div_le_div_of_nonneg_right middle (by positivity)
    have same : (P.tile v).signedAngle = (P.tile j).signedAngle := by
      unfold UnitSquare.signedAngle
      rw [eq]
    rw [same]
    rw [← UnitSquare.abs_signedAngle] at fit
    by_cases sign : 0 ≤ (P.tile j).signedAngle
    · rw [abs_of_nonneg sign] at fit
      simpa [b,directed,sign] using fit
    rw [abs_of_neg (not_le.mp sign),← abs_neg,neg_sub] at fit
    simpa [b,directed,sign,sub_eq_add_neg,add_comm,a,x] using fit
  rw [Chords.same_inclination eq] at hv
  linarith [(abs_le.mp hv).2]

/-- The high tile in the simultaneous selection and the two lower
orientations satisfy the quantitative separation for the clock test. -/
theorem clock_angles {a : ℝ} (pa : 0 < a) (hx : 1 ≤ x)
    (big : 2 * √(2 * a) ≤ x) (wide : 4 * a / (√(2 * a) / 2) ≤ x)
    (wx : L ^ (1 / 5 : ℝ) = x ^ 6)
    (lo : 1 / x ^ 2 ≤ δ) (hg : γ * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)))
    (angles : HighAt P (2 * a) (γ * x ^ 6)) :
    let t := 2 * a / x ^ 12
    0 < γ ∧ 0 ≤ t ∧ 2 * t ≤ γ ∧ (t + γ ^ 2) * x ^ 12 ≤ 10 * a ∧
    SingleHigh P.pinwheelCompletion δ t γ := by
  have px := zero_lt_one.trans_le hx
  have pg : 0 < γ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hg.1) (by positivity)
  have cap := hg.2.trans (big.trans (le_self_pow₀ hx (by decide : 4 ≠ 0)))
  have low := (div_le_iff₀ (by positivity : 0 < √(2 * a) / 2)).mp
    (wide.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
  have sep : 2 * (2 * a / x ^ 12) ≤ γ := by
    field_simp
    linarith only [low,mul_le_mul_of_nonneg_right hg.1 (by positivity : 0 ≤ x ^ 6)]
  refine ⟨pg,by positivity,sep,?_,le_trans ?_ lo,by linarith,?_⟩
  · have h := pow_le_pow_left₀ (by positivity) hg.2 2
    rw [mul_pow (2 : ℝ) _ 2,Real.sq_sqrt (by positivity)] at h
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < x ^ 6)
    rw [div_mul_eq_mul_div,one_mul]
    exact cap.trans_eq (by field_simp)
  rintro (i|i)
  · have h := angles i
    rw [wx,← pow_mul] at h
    change (P.tile i).inclination ≤ _ ∨ (P.tile i).inclination = _
    exact h.imp (fun l => (le_div_iff₀ (by positivity)).mpr l)
      (fun e => mul_right_cancel₀ (by positivity : x ^ 6 ≠ 0) e)
  left
  rw [show (P.pinwheelCompletion (.inr i)).inclination = 0 from
    gridSquare_inclination (i.1.gridIndex i.2)]
  positivity

end SquarePacking.WastedSpace.SharpWaste.Gap
