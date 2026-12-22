module

public import SquarePacking.Fourier.DiagonalEstimate
public import SquarePacking.Transport.RealPrediction
public import SquarePacking.WastedSpace.TiltCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy at a separated inclination with both signs allowed -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

/-- On a square, the pointwise density bound also gives a section
envelope. Over the whole interval its cost is just L times the cap. -/
private theorem envelope (t : ℝ) (d : TransportDirection) :
    ∃ Y : ℝ → ℝ≥0∞, Measurable Y ∧ (∫⁻ y, Y y) ≤ ENNReal.ofReal (t ^ 2 * L) ∧
      ∀ p : Point, ENNReal.ofReal (P.smallAngleDensity t (d.physical p)) ≤ Y p.2 := by
  refine ⟨(Icc 0 L).indicator (fun _ => ENNReal.ofReal (t ^ 2)),
    measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_mul (sq_nonneg _)]
  intro p
  by_cases h : p.2 ∈ Icc 0 L
  · rw [indicator_of_mem h]
    exact ENNReal.ofReal_le_ofReal (P.smallAngleDensity_le ..)
  have out (i) : d.physical p ∉ (P.tile i).openTile := by
    intro hi
    have inside := P.openTile_subset i hi
    apply h
    cases d with
    | vertical => exact Ioo_subset_Icc_self inside.2
    | horizontal => exact Ioo_subset_Icc_self inside.1
  simp only [Packing.smallAngleDensity, P.weightDensity_of_outside _ out,
    ENNReal.ofReal_zero, zero_le]

private theorem cutoff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (low : a ≤ b / 2)
    (sep : ∀ i, (P.tile i).inclination ≤ a ∨ b ≤ (P.tile i).inclination) (i : Fin n) :
    saturationBump ((P.tile i).inclination / (b / 2)) =
      saturationBump ((P.tile i).inclination / a) := by
  have nn := (P.tile i).inclination_nonneg
  rcases sep i with h | h
  · have full (x : ℝ) (hx : a ≤ x) : saturationBump ((P.tile i).inclination / x) = 1 := by
      apply saturationBump.one_of_mem_closedBall
      change dist _ 0 ≤ 1
      rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg nn (ha.le.trans hx)),
        div_le_one (ha.trans_le hx)]
      exact h.trans hx
    rw [full _ low, full _ le_rfl]
  · have empty (x : ℝ) (hp : 0 < x) (hx : x ≤ b / 2) :
        saturationBump ((P.tile i).inclination / x) = 0 := by
      apply saturationBump.zero_of_le_dist
      change 2 ≤ dist _ 0
      rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg nn hp.le), le_div_iff₀ hp]
      linarith
    rw [empty _ (half_pos hb) le_rfl, empty _ ha low]

/-- Keep the contribution of the stopped labels proportional to the
actual low-angle energy scale a²L². No common sign is assumed. -/
theorem low_energy :
    ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
      {a b v : ℝ}, 1 ≤ L → 1 ≤ P.waste → 0 < a → a ≤ b / 2 → b ≤ 1 →
      (∀ i, (P.tile i).inclination ≤ a ∨ b ≤ (P.tile i).inclination) →
      a ≤ v → v ≤ δ →
      let E := P.waste
      P.smallAngleEnergy a ≤ A * (E / b + v * E ^ 2 + a ^ 2 * L * E / v) := by
  obtain ⟨C, K, δ, hC, hK, hd, predict⟩ := exists_pinwheel_directional_prediction_with_loss.{0}
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨D, hD, estimate⟩ := exists_diagonal_estimate K hK
  let u := min δ (min (1 / (4 * K)) (min (slopeCutoffAngle / 2) (1 / 16)))
  let A := 2 * D + 2 * C * (N + 16)
  have hs := slopeCutoffAngle_pos
  refine ⟨A, by unfold A; positivity, u, by unfold u; positivity, ?_⟩
  intro L n P a b v hl big ha low one sep av small E
  obtain ⟨vd, sm⟩ := le_min_iff.mp small
  obtain ⟨vk, sm⟩ := le_min_iff.mp sm
  obtain ⟨cut, tiny⟩ := le_min_iff.mp sm
  have ep : 0 < E := zero_lt_one.trans_le big
  have vp := ha.trans_le av
  have lp := zero_le_one.trans hl
  have bp : 0 < b := by linarith
  let T := 2 * E * a
  let R := E * v
  let Z := 2 * a + 4 * a ^ 2 * L / R
  have rp : 0 < R := mul_pos ep vp
  have te : T / E = 2 * a := by unfold T; field_simp
  have re : R / E = v := by unfold R; field_simp
  have zp : 0 ≤ Z := by unfold Z; positivity
  have vk' : 4 * K * v ≤ 1 := by linarith [(le_div_iff₀ (by positivity)).mp vk]
  have pred (d : TransportDirection) :=
    predict _ P lp lp T R ep (by unfold T; positivity) rp (re.le.trans vd) N hN.le
      (coarse _ P lp lp) (u := K * v) (mul_pos hK vp) (by rw [re]) d Z (Or.inr (by
        constructor
        · rw [te]; exact le_add_of_nonneg_right (by positivity)
        obtain ⟨Y, m, mass, bound⟩ := envelope P (T / E) d
        refine ⟨Y, m, mass.trans (ENNReal.ofReal_le_ofReal ?_), bound⟩
        rw [te]
        unfold Z
        rw [mul_add, mul_div_cancel₀ _ rp.ne']
        linarith [mul_pos rp ha]))
  let V := C * (N * v ^ 2 + 2 * a)
  have ready : P.smallAngleEnergy a ≤ D * (E / (b / 2) + v * E ^ 2) +
      2 * (V + 2 * (2 * (C * Z))) * E ^ 2 := by
    apply estimate P hl hl big ha av tiny vk' (by linarith) (half_pos bp) (by linarith)
      (cutoff P ha bp low sep) (by positivity) (by unfold V; positivity)
    have h (d) := pred d
    unfold Packing.DirectionalPhasePrediction at h
    dsimp only at h
    rw [show R / P.waste = v from re] at h
    simp only [Packing.tiltBand_self, Nat.cast_zero, zero_mul, zero_div, mul_zero,
      add_zero, show R ^ 2 / P.waste ^ 2 = v ^ 2 by rw [← div_pow, re],
      show T / P.waste = 2 * a from te] at h
    choose s F G ext mg bad good using h
    let B := G .horizontal ∩ G .vertical
    refine ⟨s, F, B, ext, (mg _).inter (mg _), ?_, ?_⟩
    · unfold B
      rw [compl_inter]
      apply (lintegral_union_le ..).trans
      apply (add_le_add (bad _) (bad _)).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
    · intro d
      apply le_trans _ (good d)
      apply lintegral_mono_set
      cases d with
      | horizontal => exact inter_subset_left
      | vertical => exact inter_subset_right
  have z : Z * E ^ 2 = 2 * a * E ^ 2 + 4 * (a ^ 2 * L * E / v) := by
    unfold Z R
    field_simp
  have w : V * E ^ 2 ≤ C * (N + 2) * (v * E ^ 2) := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right (pow_le_of_le_one vp.le (by linarith : v ≤ 1)
      (by decide : (2 : ℕ) ≠ 0)) (show 0 ≤ C * N * E ^ 2 by positivity),
      mul_le_mul_of_nonneg_right av (show 0 ≤ C * E ^ 2 by positivity)]
  rw [show E / (b / 2) = 2 * (E / b) by ring] at ready
  unfold A
  have num : 0 ≤ a ^ 2 * L * E / v := by positivity
  have extra : 0 ≤ E / b := by positivity
  have mid : 0 ≤ v * E ^ 2 := by positivity
  linarith only [ready, w, congrArg (fun x => C * x) z,
    mul_le_mul_of_nonneg_right av (show 0 ≤ C * E ^ 2 by positivity),
    mul_nonneg hD.le mid, mul_nonneg hD.le num, mul_nonneg hC.le extra,
    mul_nonneg (mul_pos hC hN).le extra, mul_nonneg (mul_pos hC hN).le num,
    mul_nonneg hC.le mid]

end SquarePacking.WastedSpace.NonintegerOptima
