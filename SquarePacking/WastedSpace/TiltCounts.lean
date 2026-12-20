module

public import SquarePacking.Fourier.DiagonalRigidity
public import SquarePacking.WastedSpace.BoundaryCost
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How many tiles must turn?

The boundary phase controls the number of nonupright squares. In the other direction,
the diagonal energy estimate bounds the entire tail of the inclination distribution.
Neither result restricts the number of distinct orientations.
-/

@[expose] public section
noncomputable section

namespace SquarePacking

namespace Packing

variable {n : ℕ} {a b : ℝ}

/-- Count tiles at or above a given absolute inclination. -/
def tiltTail (P : Packing (Fin n) a b) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i => x ≤ (P.tile i).inclination).card

/-- The count excludes upright tiles, including when every tile is upright. -/
def tiltedCount (P : Packing (Fin n) a b) : ℕ :=
  (Finset.univ.filter fun i => 0 < (P.tile i).inclination).card

theorem smallAngleEnergy_le_tiltedCount (P : Packing (Fin n) a b) (x : ℝ) :
    P.smallAngleEnergy x ≤ x ^ 2 * P.tiltedCount := by
  rw [smallAngleEnergy, tiltedCount, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (P.tile i).inclination_nonneg
  split_ifs with h₁ h₂
  · gcongr
  · rw [le_antisymm (le_of_not_gt h₂) h]
    norm_num
  · positivity
  · exact le_rfl

theorem tiltTail_le_energy (P : Packing (Fin n) a b) {x : ℝ} (hx : 0 ≤ x) :
    P.tiltTail x * x ^ 2 ≤ P.angularEnergy := by
  rw [tiltTail, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, angularEnergy]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · gcongr
  · positivity

/-- Charge a band of inclinations to its truncated energy, leaving a smaller tail. -/
theorem tiltTail_step (P : Packing (Fin n) a b) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    P.tiltTail x * x ^ 2 ≤ P.smallAngleEnergy y + P.tiltTail y * x ^ 2 := by
  simp only [tiltTail, smallAngleEnergy, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : x ≤ (P.tile i).inclination
  · rw [ite_eq_left hi]
    by_cases above : y ≤ (P.tile i).inclination
    · rw [ite_eq_left above]
      exact le_add_of_nonneg_left (by split <;> positivity)
    · rw [ite_eq_right above, ite_eq_left (le_of_not_ge above), add_zero]
      gcongr
  · rw [ite_eq_right hi]
    split_ifs <;> positivity

end Packing

namespace WastedSpace

private theorem boundary_count_bound :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ}, 0 < L →
      ∀ (P : Packing (Fin n) L L) {t : ℝ}, 0 < t → t ≤ δ →
        L * integerDistance L ≤ B * (P.waste / t + t ^ 2 * P.tiltedCount) := by
  obtain ⟨C, K, δ, hC, hK, hδ, cost⟩ := exists_boundaryPhaseCost
  refine ⟨C * (3 + K ^ 2), by positivity, min δ 1, lt_min hδ one_pos, ?_⟩
  intro L n hL P t ht hsmall
  have hE := P.waste_nonneg hL.le hL.le
  have he : P.waste ≤ P.waste / t :=
    (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hE (le_min_iff.mp hsmall).2)
  have hc := (cost hL hL P t ht (le_min_iff.mp hsmall).1).1
  obtain ⟨lo, hi⟩ := boundaryPhaseDefect_bounds L
  have hd : 0 ≤ integerDistance L := abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (by linarith : integerDistance L ≤ boundaryPhaseDefect L)
    hL.le).trans (hc.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have step := P.smallAngleEnergy_le_tiltedCount (K * t)
  have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi hE) ht.le
  simp only [mul_div_assoc] at h₁ ⊢
  linarith only [step, h₁, he, show 0 ≤ K ^ 2 * (P.waste / t) by positivity,
    show 0 ≤ t ^ 2 * (P.tiltedCount : ℝ) by positivity]

/-- With p = L dist(L, ℤ), the waste E and the number T of nonupright tiles satisfy
p³ ≤ C E² (p + T). At half-integer sides this gives E ≳ L^(3/2) / √(L + T). -/
theorem tiltedCount_tradeoff :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ}, 0 < L → ∀ P : Packing (Fin n) L L,
      let p := L * integerDistance L
      p ^ 3 ≤ C * P.waste ^ 2 * (p + P.tiltedCount) := by
  obtain ⟨B, hB, δ, hδ, bound⟩ := boundary_count_bound
  let d := min (δ ^ 2) (1 / (2 * B))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨(2 * B) ^ 2 / d, by positivity, ?_⟩
  intro L n hL P p
  have hp : 0 ≤ p := mul_nonneg hL.le (abs_nonneg _)
  rcases hp.eq_or_lt with h | hp
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    positivity
  let T : ℝ := P.tiltedCount
  have hT : 0 ≤ T := by unfold T; positivity
  have hpt : 0 < p + T := by positivity
  let t := Real.sqrt (d * p / (p + T))
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : t ^ 2 * (p + T) = d * p := by
    rw [show t ^ 2 = d * p / (p + T) from Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ hpt.ne']
  have hs : t ^ 2 ≤ d :=
    (mul_le_mul_iff_left₀ hpt).mp (ht₂.trans_le (by gcongr; linarith))
  have hsmall : t ≤ δ := by nlinarith [hs.trans (min_le_left (δ ^ 2) (1 / (2 * B)))]
  have half : B * (t ^ 2 * T) ≤ p / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp
      (show d ≤ 1 / (2 * B) from min_le_right ..)
    have hh' := mul_le_mul_of_nonneg_right hh hp.le
    have ht' : t ^ 2 * T ≤ d * p := ht₂ ▸ (by gcongr; linarith : t ^ 2 * T ≤ t ^ 2 * (p + T))
    linarith only [hh', mul_le_mul_of_nonneg_left ht' hB.le]
  have cost : p ≤ B * (P.waste / t + t ^ 2 * T) := bound hL P ht hsmall
  have hpt' : p * t ≤ 2 * B * P.waste := by
    apply (le_div_iff₀ ht).mp
    rw [mul_div_assoc]
    linarith
  have hsq := pow_le_pow_left₀ (mul_pos hp ht).le hpt' 2
  calc
    p ^ 3 = (p * t) ^ 2 * (p + T) / d := by
      rw [eq_div_iff hd.ne', mul_pow p t 2, mul_assoc (p ^ 2), ht₂]
      ring
    _ ≤ (2 * B * P.waste) ^ 2 * (p + T) / d := by gcongr
    _ = _ := by unfold T; ring

private theorem energy_at_double_scale {E R t : ℝ} (hE : 0 ≤ E) (hER : E ≤ R)
    (hR : 1 ≤ R) (ht : 0 < t) (ht' : t ≤ 1) (hsize : 1 ≤ R * t ^ 3) :
    1 + E / (2 * t) ^ 2 + 2 * t * E ^ 2 ≤ 4 * (R ^ 2 * t) := by
  have hr : 0 < R := by linarith
  have h₁ : 1 ≤ R ^ 2 * t := by
    calc
      1 ≤ R * t ^ 3 := hsize
      _ ≤ R ^ 2 * t := by
        gcongr
        · nlinarith
        · exact pow_le_of_le_one ht.le ht' (by decide)
  have h₂ : E / (2 * t) ^ 2 ≤ R ^ 2 * t := by
    rw [div_le_iff₀ (by positivity)]
    calc
      E ≤ R := hER
      _ ≤ R * (R * t ^ 3) := le_mul_of_one_le_right hr.le hsize
      _ ≤ R ^ 2 * t * (2 * t) ^ 2 := by
        linarith only [show 0 ≤ R ^ 2 * t ^ 3 by positivity]
  have h₃ : 2 * t * E ^ 2 ≤ 2 * t * R ^ 2 := by gcongr
  linarith

/-- The sharp tail upper bound in scale variables. If E ≤ R, R ≥ 1 and R s³ ≥ 1,
at most C R² / s³ tiles have inclination at least s². The square-packing application
uses R of order L^(3/5), so the count above x = s² is O(L^(6/5) / x^(3/2)). -/
theorem tiltTail_bound :
    ∃ C > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 < b → ∀ P : Packing (Fin n) a b,
      ∀ {R s : ℝ}, 1 ≤ R → P.waste ≤ R → 0 < s → 1 ≤ R * s ^ 3 →
        P.tiltTail (s ^ 2) * s ^ 3 ≤ C * R ^ 2 := by
  obtain ⟨B, hB, δ, hδ, small⟩ := exists_diagonal_energy_bound
  obtain ⟨A, hA, allAngles⟩ := exists_realPacking_angularEnergy_bound.{0}
  let d := min (δ / 2) 1
  have hd : 0 < d := lt_min (by positivity) one_pos
  let C := max (A / d) (8 * B)
  have hc : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hc, ?_⟩
  intro a b n ha hb P R s hR hER hs hsize
  have hE := P.waste_nonneg ha.le hb.le
  have hR' : 0 < R := by linarith
  have coarse (t : ℝ) (ht : d ≤ t) :
      P.tiltTail (t ^ 2) * t ^ 3 ≤ C * R ^ 2 := by
    have ht' := hd.trans_le ht
    have ha' : A ≤ C * t :=
      (div_le_iff₀ hd).mp (show A / d ≤ C from le_max_left ..) |>.trans
        (mul_le_mul_of_nonneg_left ht hc.le)
    apply (mul_le_mul_iff_left₀ ht').mp
    calc
      _ = P.tiltTail (t ^ 2) * (t ^ 2) ^ 2 := by ring
      _ ≤ P.angularEnergy := P.tiltTail_le_energy (sq_nonneg t)
      _ ≤ A * P.waste ^ 2 := allAngles _ P ha.le hb.le
      _ ≤ C * t * R ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (d / s) (by norm_num : (1 : ℝ) < 2)
  have hreach := (div_lt_iff₀ hs).mp hm
  clear hm
  induction m generalizing s with
  | zero => exact coarse s (by simpa using hreach.le)
  | succ m ih =>
    by_cases large : d ≤ s
    · exact coarse s large
    have hs' := lt_of_not_ge large
    have hδ' : 2 * s ≤ δ := by linarith [hs'.le.trans (min_le_left (δ / 2) 1)]
    have hdouble : 1 ≤ R * (2 * s) ^ 3 := by
      exact hsize.trans (by gcongr; linarith)
    have next := ih (s := 2 * s) (by positivity) hdouble (by
      rw [pow_succ, mul_assoc] at hreach
      exact hreach)
    have energy := (small ha hb P (by positivity) hδ').trans (mul_le_mul_of_nonneg_left
      (energy_at_double_scale hE hER hR hs (hs'.le.trans (min_le_right ..)) hsize) hB.le)
    have step := P.tiltTail_step (sq_nonneg s) ((2 * s) ^ 2)
    have cB : 8 * B ≤ C := le_max_right ..
    have hb' := mul_le_mul_of_nonneg_right cB (show 0 ≤ R ^ 2 * s by positivity)
    have hnext := mul_le_mul_of_nonneg_right next hs.le
    apply (mul_le_mul_iff_left₀ hs).mp
    linarith only [step, energy, hb', hnext, show 0 ≤ C * R ^ 2 * s by positivity]

end WastedSpace

end SquarePacking
