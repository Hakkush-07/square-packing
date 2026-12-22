module

public import SquarePacking.WastedSpace.TailProfiles.Moment
public import SquarePacking.WastedSpace.TailProfiles.Prediction
public import SquarePacking.WastedSpace.TailProfiles.Smoothing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The localized single-mode estimate -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

open Real

/-- The single-mode detector controls all the energy in the window. -/
theorem detector :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {a : ℝ} {n : ℕ} (P : Packing (Fin n) a a),
      1 ≤ a → 1 ≤ P.waste → ∀ {s : ℝ}, 0 < s → s ≤ 1 / 16 → √s ≤ δ →
      ∑ i, weights P s i ≤ C * expense P s := by
  obtain ⟨C, K, δ, cp, kp, dp, predict⟩ := phase_prediction
  obtain ⟨A, hA, translation⟩ := exists_packing_phase_translation_at_scales.{0} 1 zero_lt_one
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨S, hS, D, hD, derivatives⟩ := mollified
  obtain ⟨G, hG, bound⟩ := moment
  let W := C + 10 * A
  let J := 9 * G * (1 + S) + 260 * N + 16 * D * 9
  have wp : 0 < W := by unfold W; positivity
  have jp : 0 < J := by unfold J; positivity
  refine ⟨J + 2 * W, δ, by positivity, dp, ?_⟩
  intro a n P ha hE r hr hr₁ hδ
  have ha' := zero_le_one.trans ha
  let Q := P.realCompletion ha' ha'
  let E := P.waste
  let R := E * r
  let T := E * (2 * r ^ 2)
  let h := 1 / (E ^ 2 * (r * √r))
  let w := K * √r
  have he : 0 < E := zero_lt_one.trans_le hE
  have hL := sq_pos_of_pos he
  have hR : 0 < R := mul_pos he hr
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hw : 0 < w := by unfold w; positivity
  have hrE : 1 * (R / P.waste) = r := by change 1 * (R / E) = r; unfold R; field_simp
  have htE : 2 * r ^ 2 ≤ T / P.waste := by change _ ≤ T / E; unfold T; field_simp; exact le_rfl
  have hsmall : 2 * (1 * R) / E ≤ 1 / 2 := by
    rw [show 2 * (1 * R) / E = 2 * (1 * (R / P.waste)) by unfold E; ring, hrE]
    linarith
  have sm : r ≤ 1 := by linarith
  have r₂ : r ^ 2 ≤ 1 := by nlinarith
  obtain ⟨xp, ex, _, _, lp, sj, _, _⟩ := costs P he hr sm
  obtain ⟨width, shiftCost, derivCost⟩ := smoothing_costs P he hr sm
  obtain ⟨cap, pred⟩ := predict P ha hE hr hr₁ hδ
  choose s F ext good using pred
  let Z (p : Point) := ((F .horizontal).scaledPackingPhase .horizontal Q.tiles r (E ^ 2) p,
    (F .vertical).scaledPackingPhase .vertical Q.tiles r (E ^ 2) p)
  have mz (d : TransportDirection) := (F d).measurable_scaledPackingPhase d Q.tiles Q.disjoint
    hr (show 2 * r < Real.pi / 2 by linarith [Real.pi_gt_three]) (E ^ 2)
  have mZ : Measurable Z := (mz .horizontal).prodMk (mz .vertical)
  have hZ (p : Point) : ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1 := ⟨norm_gridPhase _, norm_gridPhase _⟩
  let κ := Fourier.detectorMollifier h
  obtain ⟨prob, supp⟩ := Fourier.detectorMollifier_probability hh
  let : IsProbabilityMeasure κ := prob
  let ν := mask P r
  have mass : ν univ = ENNReal.ofReal ((∑ i, weights P r i) / E ^ 2) :=
    P.mass_phaseEnergyMeasure (wpos P hr) he
  let : IsFiniteMeasure ν := ⟨mass.trans_lt ENNReal.ofReal_lt_top⟩
  have err (d : TransportDirection) (e : Point) (hx : |e.1| ≤ h) (hy : |e.2| ≤ h) :
      (∫⁻ q, ‖d.component q.2 - d.component (Z (q.1 + e))‖ₑ ∂ν) ≤
        ENNReal.ofReal (W * loss P r) := by
    let z := (F d).scaledPackingPhase d Q.tiles r (E ^ 2)
    have component (p : Point) : d.component (Z p) = z p := by cases d <;> rfl
    simp only [component]
    have step := translation (Fin n) P Q T R he hT hR (by rw [hrE]; linarith)
      hw (by linarith) d (F d) e hx hy
    dsimp only at step
    rw [hrE] at step
    apply (P.weighted_shifted_centerPhase_error d (mask_le P hr htE) (mz d) e (good d) step).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold W
    linarith only [mul_le_mul_of_nonneg_left shiftCost hA.le]
  have lower := Fourier.diagonal_mass_le_moment ν κ mZ hZ (P.ae_unit_centerPhase _) (B :=
    ENNReal.ofReal (W * loss P r) + ENNReal.ofReal (W * loss P r)) (by
      filter_upwards [supp] with e he'
      rw [lintegral_add_left (f := fun q : Point × (ℂ × ℂ) => ‖q.2.1 - (Z (q.1 + e)).1‖ₑ)
        (measurable_snd.fst.sub ((mZ.comp (measurable_fst.add_const e)).fst)).eNorm]
      exact add_le_add (err .horizontal e he'.1 he'.2) (err .vertical e he'.1 he'.2))
  let ψ (p : Point) := Fourier.averagedInverseMode κ Z 1 1 ((E ^ 2)⁻¹ • p)
  have hs := derivatives P ha' he zero_lt_one hR hh width hsmall hw cap s F ext 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hrE, one_mul]; exact r₂)
  dsimp only at hs
  rw [hrE] at hs
  obtain ⟨smooth, dx, incoming, budget⟩ := hs
  have hB : 0 ≤ D * (9 * expense P r) := by positivity
  have upper := bound P ha hE (m := 1) (n := 1) (M := 1) (ψ := ψ)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num) hr (by nlinarith) r₂ hS hB smooth
    (fun p => Fourier.norm_averagedInverseMode_le κ hZ 1 1 _) dx incoming
    (budget.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left derivCost hD.le)))
  have ub : ‖P.weightedModeMoment (weights P r) 1 1 ψ‖ ≤ J * expense P r := by
    have henergy : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ep : 0 ≤ P.waste := he.le
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at upper
    apply upper.trans
    have e₂ : r ^ 2 * P.angularEnergy ≤ N * expense P r := by
      have h := (le_div_iff₀ hL).mp sj
      apply (mul_le_mul_of_nonneg_left (coarse (Fin n) P ha' ha') (sq_nonneg r)).trans
      linarith only [mul_le_mul_of_nonneg_left h hN.le]
    rw [mul_div_assoc (9 * G * (1 + S))]
    unfold J
    linarith only [e₂, mul_le_mul_of_nonneg_left ex (by positivity : 0 ≤ 9 * G * (1 + S))]
  rw [mass] at lower
  unfold ν mask at lower
  rw [Fourier.translatedMoment_eq_weighted P (wpos P hr) he κ mZ hZ,
    ← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hL.le) (norm_nonneg _)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at lower
  let Y := ‖P.weightedModeMoment (weights P r) 1 1 ψ‖
  change (∑ i, weights P r i) / E ^ 2 ≤
    (E ^ 2)⁻¹ * Y + (W * loss P r + W * loss P r) at lower
  apply ((div_le_iff₀ hL).mp lower).trans
  calc
    _ = Y + 2 * W * expense P r := by
      change ((E ^ 2)⁻¹ * Y + (W * (expense P r / E ^ 2) + W * (expense P r / E ^ 2))) * E ^ 2 = _
      field_simp
      ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add ub le_rfl

end SquarePacking.WastedSpace.TailProfiles
