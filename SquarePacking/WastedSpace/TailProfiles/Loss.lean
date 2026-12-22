module

public import SquarePacking.WastedSpace.TailProfiles.Variation
public import SquarePacking.WastedSpace.TailProfiles.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalizing the three costs in the diagonal estimate -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

open Real

variable {a s : ℝ} {n : ℕ}

def expense (P : Packing (Fin n) a a) (s : ℝ) :=
  P.waste / s ^ 2 + P.waste ^ 2 * (s * √s) + projection P s * variation P s

def loss (P : Packing (Fin n) a a) (s : ℝ) := expense P s / P.waste ^ 2

theorem costs (P : Packing (Fin n) a a) (ep : 0 < P.waste) (sp : 0 < s) (sm : s ≤ 1) :
    let E := P.waste
    let W := expense P s
    let J := loss P s
    0 < W ∧ E / s ^ 2 ≤ W ∧ E ^ 2 * (s * √s) ≤ W ∧ projection P s * variation P s ≤ W ∧
    0 < J ∧ s ^ 2 ≤ J ∧ s * √s ≤ J ∧ projection P s * variation P s / E ^ 2 ≤ J := by
  intro E W J
  have gp := projection_nonneg P s
  have vp := variation_nonneg P s
  have wp : 0 < W := by unfold W expense; positivity
  have a₁ : E / s ^ 2 ≤ W := by
    apply le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have a₂ : E ^ 2 * (s * √s) ≤ W := by
    apply le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  have a₃ : projection P s * variation P s ≤ W := le_add_of_nonneg_left (by positivity)
  have lp : 0 < J := div_pos wp (sq_pos_of_pos ep)
  have lj : s * √s ≤ J := (le_div_iff₀' (sq_pos_of_pos ep)).mpr a₂
  have lt : s ≤ √s := by nlinarith [sq_sqrt sp.le, sqrt_nonneg s]
  refine ⟨wp, a₁, a₂, a₃, lp, ?_, lj, div_le_div_of_nonneg_right a₃ (sq_nonneg _)⟩
  rw [sq]
  exact (mul_le_mul_of_nonneg_left lt sp.le).trans lj

theorem mass_cost (P : Packing (Fin n) a a) (hE : 1 ≤ P.waste)
    (sp : 0 < s) (sm : s ≤ 1) {C : ℝ} (cp : 0 < C) :
    let E := P.waste
    C * (1 + E / (2 * s) ^ 2 + 2 * s * E ^ 2) * s / E ^ 2 ≤ 4 * C * loss P s := by
  intro E
  have ep : 0 < E := zero_lt_one.trans_le hE
  obtain ⟨_, e, _, _, jp, sj, _, _⟩ := costs P ep sp sm
  have e' : E / (2 * s) ^ 2 ≤ E / s ^ 2 :=
    div_le_div_of_nonneg_left ep.le (by positivity) (by nlinarith [sq_nonneg s])
  have one : 1 ≤ E / s ^ 2 := (one_le_div (by positivity)).mpr
    (le_trans (by nlinarith : s ^ 2 ≤ 1) hE)
  have h : (1 + E / (2 * s) ^ 2) * s ≤ 2 * expense P s := by
    apply (mul_le_of_le_one_right (by positivity) sm).trans
    linarith only [one, e', e]
  rw [div_le_iff₀ (by positivity : 0 < E ^ 2)]
  have eq : loss P s * E ^ 2 = expense P s := div_mul_cancel₀ _ (by positivity : E ^ 2 ≠ 0)
  have sq : s ^ 2 * E ^ 2 ≤ expense P s :=
    (mul_le_mul_of_nonneg_right sj (sq_nonneg E)).trans_eq eq
  apply le_trans _ (show 4 * C * expense P s = 4 * C * loss P s * E ^ 2 by
    rw [mul_assoc (4 * C), eq]).le
  linarith only [mul_le_mul_of_nonneg_left sq cp.le, mul_le_mul_of_nonneg_left h cp.le]

theorem excluded (P : Packing (Fin n) a a) (ha : 0 ≤ a) (ep : 0 < P.waste) (sp : 0 < s)
    (d : TransportDirection) {G : Set Point} (mg : MeasurableSet G) {B : ℝ}
    (bound : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' G) ≤ ENNReal.ofReal B) :
    (∫⁻ p in d.scaledSection (P.waste ^ 2) ⁻¹' G,
      ENNReal.ofReal (P.spreadDensity (weights P s) p)) ≤
      ENNReal.ofReal ((4 * s ^ 2 * projection P s) * B / P.waste ^ 2) := by
  obtain ⟨m, mm, im, line⟩ := lines P ha s d zero_lt_one
  rw [div_one] at im
  let Y := fun y => ENNReal.ofReal (4 * s ^ 2) * m y
  let ρ := fun p => ENNReal.ofReal (P.weightDensity (weights P s) (d.physical p))
  have mρ : Measurable ρ :=
    ((P.measurable_weightDensity _).comp d.physical.continuous.measurable).ennreal_ofReal
  have gp := projection_nonneg P s
  have row (p : Point) : ρ p ≤ Y p.2 := by
    unfold ρ
    by_cases hit : ∃ i, d.physical p ∈ (P.tile i).openTile
    · obtain ⟨i, hi⟩ := hit
      rw [P.weightDensity_of_mem _ hi, weights]
      have ni := (P.tile i).inclination_nonneg
      by_cases sel : selected s (P.tile i).inclination
      · apply le_trans _ (mul_le_mul_right (line p (.inl i) (by rw [one_smul]; exact hi) sel) _)
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * s ^ 2)]
        apply ENNReal.ofReal_le_ofReal
        apply (mul_le_of_le_one_right (sq_nonneg _) (window_range sp ni).2).trans
        linarith only [pow_le_pow_left₀ ni sel.2 2]
      simp [window_support sp ni sel]
    simp [P.weightDensity_of_outside _ (not_exists.mp hit)]
  have bad := weighted_sections_le mg mρ (measurable_const (a := (1 : ℝ≥0∞)))
    (show Measurable Y from measurable_const.mul mm) row (fun y => by simpa using bound y)
  have sc := P.lintegral_weightDensity_section ep (weights P s) d mg (fun _ => 1)
  simp only [mul_one] at bad sc
  unfold Y at bad
  rw [lintegral_const_mul _ mm] at bad
  apply sc.le.trans ((mul_le_mul_right (bad.trans (mul_le_mul_left
    (mul_le_mul_right im _) _)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * s ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * s ^ 2 * projection P s),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P.waste ^ 2)⁻¹), div_eq_inv_mul]

theorem exclusion_cost (P : Packing (Fin n) a a) (ep : 0 < P.waste) (sp : 0 < s)
    (sm : s ≤ 1) {C b B K : ℝ} (cp : 0 ≤ C) (bp : 0 < b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (proj : projection P s ≤ C * P.waste) :
    let E := P.waste
    let G := projection P s
    let V := variation P s
    let J := loss P s
    4 * s ^ 2 * G * (B * E / √s) / E ^ 2 ≤ 4 * C * B * J ∧
    4 * s ^ 2 * G * (V / (b * s ^ 2) + K * E) / E ^ 2 ≤ (4 / b + 4 * C * K) * J := by
  intro E G V J
  have hE : 0 < E := ep
  obtain ⟨_, _, _, _, jp, sj, lj, gj⟩ := costs P ep sp sm
  have tp : 0 < √s := by positivity
  constructor
  · calc
      _ ≤ 4 * s ^ 2 * (C * E) * (B * E / √s) / E ^ 2 := by gcongr
      _ = 4 * C * B * (s * √s) := by
        field_simp
        rw [sq_sqrt sp.le]
        ring
      _ ≤ _ := by gcongr
  · rw [mul_add, add_div, add_mul]
    apply add_le_add
    · apply le_trans _ (mul_le_mul_of_nonneg_left gj (by positivity : 0 ≤ 4 / b))
      apply le_of_eq
      unfold E G V
      field_simp
    · calc
        _ ≤ 4 * s ^ 2 * (C * E) * (K * E) / E ^ 2 := by gcongr
        _ = 4 * C * K * s ^ 2 := by field_simp
        _ ≤ _ := by gcongr

end SquarePacking.WastedSpace.TailProfiles
