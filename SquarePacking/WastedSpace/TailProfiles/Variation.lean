module

public import SquarePacking.WastedSpace.TailProfiles.Transport
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of the saturated secant at separated scales -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

variable {n : ℕ} {L s : ℝ}

def variation (P : Packing (Fin n) L L) (s : ℝ) :=
  ∫ p, ‖physicalGradient (transportSecant P.pinwheelCompletion s) p‖

theorem variation_nonneg (P : Packing (Fin n) L L) (s : ℝ) : 0 ≤ variation P s :=
  integral_nonneg fun _ => norm_nonneg _

theorem secant_integrable (P : Packing (Fin n) L L) (hl : 0 ≤ L) (sp : 0 < s)
    (sm : 2 * s ≤ 1) :
    Integrable (fun p => ‖physicalGradient (transportSecant P.pinwheelCompletion s) p‖) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  apply integrable_gradient ((contDiff_transportSecant _ hd sp
    (by linarith [Real.pi_gt_three])).of_le (by simp))
  exact (hasCompactSupport_orientationFields _ hd (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted).1.comp_left
      (g := fun x : ℝ => 2 * ((Real.cos (smoothSaturation s x))⁻¹ - 1)) (by simp)

theorem secant_local {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i k => Disjoint (tile i).openTile (tile k).openTile)
    {r : ℝ} (hr : 0 < r) (hsmall : 2 * r ≤ 1) (p : Point) :
    ‖physicalGradient (transportSecant tile r) p‖ ≤
      32 * (r * factor |averagedInclination tile p| r) *
        ‖physicalGradient (averagedInclination tile) p‖ := by
  let g := averagedInclination tile
  let s := smoothSaturation r (g p)
  have hs : |s| ≤ 2 * r := abs_smoothSaturation_le hr _
  have hc : 1 / 2 ≤ Real.cos s := by
    have hh := pow_le_one₀ (abs_nonneg s) (hs.trans hsmall) (n := 2)
    rw [sq_abs] at hh
    linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have hcp : Real.cos s ≠ 0 := by linarith
  let a := 2 * (Real.sin s / Real.cos s ^ 2) * saturationBump (g p / r)
  have houter : HasDerivAt (fun x => 2 * ((Real.cos x)⁻¹ - 1))
      (2 * (Real.sin s / Real.cos s ^ 2)) s := by
    simpa only [Pi.inv_apply, sub_zero, neg_neg] using
      ((((Real.hasDerivAt_cos s).inv hcp).sub_const 1).const_mul 2)
  have hder := (houter.comp (g p) (hasDerivAt_smoothSaturation r (g p))).comp_hasFDerivAt p
    (((contDiff_averagedInclination tile hd).differentiable (by simp) p).hasFDerivAt)
  have hf : fderiv ℝ (transportSecant tile r) p = a • fderiv ℝ g p := hder.fderiv
  have hden : 1 / 4 ≤ Real.cos s ^ 2 := by nlinarith [sq_nonneg (Real.cos s - 1/2)]
  rw [physicalGradient_of_smul hf, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change |a| ≤ 32 * (r * factor |g p| r)
  by_cases h : |g p| < 2 * r
  · have hdv : |Real.sin s| / Real.cos s ^ 2 ≤ 4 * |g p| := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hcp)]
      linarith only [Real.abs_sin_le_abs (x := s), show |s| ≤ |g p| from
        abs_smoothSaturation_le_self _ _, mul_le_mul_of_nonneg_left hden (abs_nonneg (g p))]
    have ha : |a| ≤ 8 * |g p| := by
      simp only [a, abs_mul, abs_div, abs_of_nonneg saturationBump.nonneg,
        abs_of_nonneg (sq_nonneg (Real.cos s)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply (mul_le_of_le_one_right (by positivity) saturationBump.le_one).trans
      linarith
    apply ha.trans
    rw [factor, mul_min_of_nonneg _ _ hr.le, mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · field_simp
      linarith [abs_nonneg (g p)]
    · rcases (abs_nonneg (g p)).eq_or_lt with z | hp
      · simp [← z]
      field_simp
      linarith [pow_le_pow_left₀ hp.le h.le 2]
  · have z : saturationBump (g p / r) = 0 := by
      apply saturationBump.zero_of_le_dist
      change 2 ≤ dist (g p / r) 0
      rw [Real.dist_0_eq_abs, abs_div, abs_of_pos hr, le_div_iff₀ hr]
      exact not_lt.mp h
    simp only [a, z, mul_zero, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg hr.le (factor_nonneg (abs_nonneg _) hr.le))

/-- Normalized variation at scales where the rate is used. -/
def charge (P : Packing (Fin n) L L) (s : ℝ) :=
  if 2 * s ≤ 1 then variation P s / s else 0

theorem charge_nonneg (P : Packing (Fin n) L L) (sp : 0 < s) : 0 ≤ charge P s := by
  unfold charge
  split
  · exact div_nonneg (variation_nonneg _ _) sp.le
  · exact le_rfl

theorem charge_sum :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ S : Finset ℝ, Separated S → (∀ s ∈ S, 0 < s) →
        ∑ s ∈ S, charge P s ≤ C * P.waste := by
  obtain ⟨C, cp, bound⟩ := exists_integral_orientationGradient_bound.{0}
  refine ⟨640 * C, by positivity, ?_⟩
  intro L n P hl S sep pos
  let tile := P.pinwheelCompletion
  let g := averagedInclination tile
  have hd := P.pinwheelCompletion_disjoint hl hl
  have vol := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨ig, _, h⟩ := bound _ tile hd (ne_top_of_le_ne_top ENNReal.ofReal_ne_top vol.le)
  rw [vol, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)] at h
  have budget : (∫ p, ‖physicalGradient g p‖) ≤ C * P.waste :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans h
  let F := S.filter fun s => 2 * s ≤ 1
  have sub : F ⊆ S := Finset.filter_subset ..
  have ok (s) (hs : s ∈ F) := secant_integrable P hl (pos _ (sub hs)) (Finset.mem_filter.mp hs).2
  unfold charge variation
  rw [← Finset.sum_filter, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (by norm_num : (0 : ℝ) ≤ 640))
  simp_rw [← integral_div]
  rw [← integral_finsetSum F (fun s hs => (ok s hs).div_const s), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum F (fun s hs => (ok s hs).div_const s))
    (ig.const_mul 640)
  intro p
  calc
    _ ≤ ∑ s ∈ F, 32 * factor |g p| s * ‖physicalGradient g p‖ := by
      apply Finset.sum_le_sum
      intro s hs
      have sp := pos s (sub hs)
      rw [div_le_iff₀ sp]
      apply (secant_local tile hd sp (Finset.mem_filter.mp hs).2 p).trans_eq
      unfold g
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith only [factor_sum (sep.subset sub) (fun s hs => pos s (sub hs)) (abs_nonneg (g p))]

end SquarePacking.WastedSpace.TailProfiles
