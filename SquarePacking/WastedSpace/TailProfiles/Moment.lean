module

public import SquarePacking.WastedSpace.TailProfiles.Mode
public import SquarePacking.Fourier.RealPackingMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subtracting the two background bounds -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

open Fourier

theorem moment :
    ∃ K > (0 : ℝ), ∀ {a : ℝ} {N : ℕ} (P : Packing (Fin N) a a)
      (ha : 1 ≤ a),
      let Q := P.realCompletion (zero_le_one.trans ha) (zero_le_one.trans ha)
      1 ≤ P.waste →
      ∀ {m n : ℤ} {M s S B : ℝ} {ψ : Point → ℂ},
      let Λ := s ^ 2
      m ≠ 0 → n ≠ 0 →
      |(m : ℝ)| ≤ M → |(n : ℝ)| ≤ M → 0 < s → M * Λ ≤ 1 / 16 →
      Λ ≤ 1 → 0 ≤ S → 0 ≤ B → ContDiff ℝ 2 ψ → (∀ p, ‖ψ p‖ ≤ 1) →
      (∀ p, ‖directional (1, 0) ψ p‖ ≤ S) →
      (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) →
      ENNReal.ofReal (1 / (|(m : ℝ)| * |(n : ℝ)|)) *
        (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) +
        (∫⁻ p, ENNReal.ofReal (tileDerivativeError |(m : ℝ)| |(n : ℝ)|
          (tileField Q.tiles (fun i => slope s (Q.tiles i).inclination) ((1 : ℝ) ^ 2 • p)) ψ p)) ≤
        ENNReal.ofReal B →
      ‖P.weightedModeMoment (weights P s) m n ψ‖ₑ ≤ ENNReal.ofReal
        (9 * K * (1 + S) * P.waste / Λ + 260 * M * Λ * P.angularEnergy + 16 * B) := by
  obtain ⟨K, hK, background⟩ := exists_real_packing_background_bound.{0}
  refine ⟨K, hK, ?_⟩
  intro a N P ha Q hE m n M s S B ψ Λ hm₀ hn₀ hmM hnM sp hcut hΛ₁ hS hB cs bound hx inc cost
  have hΛ := sq_pos_of_pos sp
  let V := 9 * K * (1 + S) * P.waste / Λ
  let A := 260 * M * Λ * P.angularEnergy
  have hM := (abs_nonneg _).trans hmM
  have e₀ : 0 ≤ P.waste := zero_le_one.trans hE
  have ha' : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have v₀ : 0 ≤ V := by dsimp [V]; positivity
  have a₀ : 0 ≤ A := by dsimp [A]; positivity
  let q := 1 / (|(m : ℝ)| * |(n : ℝ)|)
  let mixed := ENNReal.ofReal q * ∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ
  let tiles := ∫⁻ p, ENNReal.ofReal (tileDerivativeError |(m : ℝ)| |(n : ℝ)|
    (tileField Q.tiles (fun i => slope s (Q.tiles i).inclination) ((1 : ℝ) ^ 2 • p)) ψ p)
  change mixed + tiles ≤ ENNReal.ofReal B at cost
  have eqn : ENNReal.ofReal (8 / (|(m : ℝ)| * |(n : ℝ)|)) = 8 * ENNReal.ofReal q := by
    rw [show 8 / (|(m : ℝ)| * |(n : ℝ)|) = 8 * q by dsimp [q]; ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
  have bg := background _ P ha ha hE hm₀ hn₀ hΛ hΛ₁ hS cs bound hx inc
  have bg' := background _ P ha ha hE hm₀ hn₀
    (show 0 < s ^ 2 / 8 by positivity) (by dsimp [Λ] at hΛ₁; linarith) hS cs bound hx inc
  rw [eqn, mul_assoc (8 : ℝ≥0∞)] at bg bg'
  have hb : ‖∑ i, window s (P.tile i).inclination •
      ∫ p in (P.tile i).openTile, ψ p * mode n p.2 * mode m p.1‖ₑ ≤
      ENNReal.ofReal V + 16 * mixed := by
    simp only [window, sub_smul, Finset.sum_sub_distrib]
    apply eNorm_sub_le.trans ((add_le_add bg bg').trans ?_)
    rw [add_add_add_comm, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← add_mul, show (8:ℝ≥0∞) + 8 = 16 by norm_num]
    have eqV : K * (1 + S) * P.waste / s ^ 2 + K * (1 + S) * P.waste / (s ^ 2 / 8) = V := by
      unfold V Λ
      ring
    rw [eqV]
  have total := weighted_mode_of_background P Q hm₀ hn₀ hmM hnM hΛ hcut cs bound
    (fun i => window s (P.tile i).inclination) (fun i => slope s (Q.tiles i).inclination)
    (fun i => window_range sp (P.tile i).inclination_nonneg)
    (fun i hi => by
      have sel : selected s (P.tile i).inclination :=
        Classical.byContradiction fun h => hi (window_support sp (P.tile i).inclination_nonneg h)
      exact ⟨sel.2, ite_eq_left sel⟩) hb
  have total' : ‖P.weightedModeMoment (weights P s) m n ψ‖ₑ ≤
      ENNReal.ofReal V + 16 * mixed + ENNReal.ofReal A + tiles := by
    simp only [tiles, one_pow, one_smul]
    exact total
  apply total'.trans
  calc
    _ ≤ ENNReal.ofReal V + ENNReal.ofReal A + 16 * (mixed + tiles) := by
      rw [mul_add]
      calc
        _ = ENNReal.ofReal V + ENNReal.ofReal A + (16 * mixed + 1 * tiles) := by simp; ac_rfl
        _ ≤ _ := by gcongr; norm_num
    _ ≤ _ := (add_le_add le_rfl (mul_le_mul_right cost _)).trans_eq (by
      rw [← ENNReal.ofReal_add v₀ a₀, ← ENNReal.ofReal_ofNat (n := 16),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
        ← ENNReal.ofReal_add (add_nonneg v₀ a₀) (by positivity)])

end SquarePacking.WastedSpace.TailProfiles
