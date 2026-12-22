module

public import SquarePacking.WastedSpace.NonintegerOptima.Centers
public import SquarePacking.WastedSpace.NonintegerOptima.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The contribution of the smaller inclination -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open Chords

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

/-- Coarse energy bounds the number of tiles with the larger inclination. -/
private theorem majority :
    ∃ d > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {a b : ℝ},
      1 ≤ L → 0 < b → b ≤ 1 → (∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b) →
      P.waste / b ≤ d * L →
      7 / 8 * L ^ 2 ≤ ((Finset.univ.filter fun i => (P.tile i).inclination = a).card : ℝ) := by
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  let d := min (1 / 16) (1 / (16 * N))
  have dp : 0 < d := by unfold d; positivity
  have d1 : d ≤ 1 / 16 := min_le_left ..
  have dn : d * (16 * N) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨d, dp, ?_⟩
  intro L n P a b hl hb one pair small
  have lp := zero_le_one.trans hl
  have he := P.waste_nonneg lp lp
  have gap := (div_le_iff₀ hb).mp small
  have card : (P.tiltTail b : ℝ) ≤ L ^ 2 / 16 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
    have pay : N * d ^ 2 ≤ 1 / 16 := by
      linarith [mul_le_of_le_one_right (show 0 ≤ d * (16 * N) by positivity)
        (show d ≤ 1 by linarith)]
    linarith only [P.tiltTail_le_energy hb.le, coarse _ P lp lp,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he gap 2) hN.le,
      mul_le_mul_of_nonneg_right pay (show 0 ≤ L ^ 2 * b ^ 2 by positivity)]
  let S := Finset.univ.filter fun i => (P.tile i).inclination = a
  have cover : n ≤ S.card + P.tiltTail b := by
    conv_lhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le S
      (Finset.univ.filter fun i => b ≤ (P.tile i).inclination))
    intro i hi
    rcases pair i with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h.ge⟩)
  have waste : P.waste ≤ L ^ 2 / 16 := by
    linarith [mul_le_of_le_one_right (mul_nonneg dp.le lp) one,
      mul_le_mul_of_nonneg_right d1 lp, le_self_pow₀ hl (by decide : 2 ≠ 0)]
  rw [Packing.waste, Fintype.card_fin] at waste
  change _ ≤ (S.card : ℝ)
  linarith only [card, waste, (by exact_mod_cast cover : (n : ℝ) ≤ S.card + (P.tiltTail b : ℝ))]

private theorem bulk {a : ℝ}
    (many : 7 / 8 * L ^ 2 ≤ ((Finset.univ.filter fun i => (P.tile i).inclination = a).card : ℝ)) :
    7 / 8 * L ^ 2 * a ^ 2 ≤ P.smallAngleEnergy a := by
  apply (mul_le_mul_of_nonneg_right many (sq_nonneg a)).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases eq : (P.tile i).inclination = a
  · simp [eq]
  · simp only [ite_eq_right eq]
    split <;> positivity

/-- The cutoff v is a large multiple of E/L. The last term in
`low_energy` then costs at most one quarter of a²L². -/
theorem rough :
    ∃ d > (0 : ℝ), ∃ B > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
      {a b : ℝ}, 1 ≤ L → 1 ≤ P.waste → 0 ≤ a → 0 < b → b ≤ 1 → a ≤ b →
      (∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b) →
      P.waste / b ≤ d * L →
      a ≤ b / 2 ∧
      7 / 8 * L ^ 2 ≤ ((Finset.univ.filter fun i => (P.tile i).inclination = a).card : ℝ) ∧
      a ^ 2 * L ^ 2 ≤ B * (P.waste / b + P.waste ^ 3 / L) := by
  obtain ⟨D, hD, many⟩ := majority
  obtain ⟨F, hF, least⟩ := smallest_angle
  obtain ⟨A, hA, u, hu, energy⟩ := low_energy
  let M := 1 + F + 4 * A
  have mp : 0 < M := by unfold M; positivity
  let d := min D (min (1 / 2) (min (1 / (2 * M)) (u / M)))
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d, dp, 2 * A * M, by positivity, ?_⟩
  intro L n P a b hl he ha hb one ab pair small
  have lp := zero_lt_one.trans_le hl
  have ep := zero_lt_one.trans_le he
  have dd : d ≤ d := le_rfl
  unfold d at dd
  obtain ⟨dD, ds⟩ := le_min_iff.mp dd
  obtain ⟨dh, ds⟩ := le_min_iff.mp ds
  obtain ⟨dm, du⟩ := le_min_iff.mp ds
  have gap := (div_le_iff₀ hb).mp small
  have z := many P hl hb one pair (small.trans (mul_le_mul_of_nonneg_right dD lp.le))
  have size := gap.trans (mul_le_of_le_one_right (mul_pos dp lp).le one)
  have fe : a * L ≤ F * P.waste := by
    have w : P.waste ≤ L / 2 := by linarith [mul_le_mul_of_nonneg_right dh lp.le]
    simpa [abs_of_nonneg ha] using least P (θ := a) hl w (fun i => by
      rw [abs_of_nonneg ha]; rcases pair i with h | h <;> linarith)
  let v := M * P.waste / L
  have vp : 0 < v := by unfold v; positivity
  have av : a ≤ v := (le_div_iff₀ lp).mpr
    (fe.trans (mul_le_mul_of_nonneg_right (by unfold M; linarith) ep.le))
  have vu : v ≤ u := by
    apply (div_le_iff₀ lp).mpr
    linarith only [mul_le_mul_of_nonneg_left size mp.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ mp).mp du) lp.le]
  have low : a ≤ b / 2 := by
    apply av.trans
    apply (div_le_iff₀ lp).mpr
    linarith only [mul_le_mul_of_nonneg_left gap mp.le, mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < 2 * M)).mp dm) (mul_pos lp hb).le]
  refine ⟨low, z, ?_⟩
  rcases ha.eq_or_lt with rfl | ap
  · simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]; positivity
  have h := energy P hl he ap low one (fun i => (pair i).imp Eq.le Eq.ge) av vu
  dsimp only at h
  have loss : A * (a ^ 2 * L * P.waste / v) ≤ a ^ 2 * L ^ 2 / 4 := by
    unfold v
    field_simp
    unfold M
    linarith
  rw [show v * P.waste ^ 2 = M * (P.waste ^ 3 / L) by unfold v; field_simp] at h
  have m1 : 1 ≤ M := by unfold M; linarith
  linarith only [h, bulk P z, loss, mul_le_mul_of_nonneg_right m1
    (show 0 ≤ A * (P.waste / b) by positivity), show 0 ≤ a ^ 2 * L ^ 2 by positivity]

/-- When E³ is small compared with L² the rough estimate suffices
to align most centres. Large b already gives the desired bound. -/
theorem refined :
    ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
      {a b : ℝ}, 1 ≤ L → 1 ≤ P.waste → 0 ≤ a → 0 < b → b ≤ 1 → a ≤ b →
      (∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b) →
      P.waste / b ≤ d * L → P.waste ^ 3 / L ≤ d * L →
      a ^ 2 * L ^ 2 ≤ C * (P.waste + P.waste ^ 3 / L) := by
  obtain ⟨d, hd, B, hB, first⟩ := rough
  obtain ⟨u, hu, J, hJ, second⟩ := sharpen
  let z := min d (min u (u / (2 * B)))
  refine ⟨z, by unfold z; positivity, max (2048 * B) J, by positivity, ?_⟩
  intro L n P a b hl he ha hb one ab pair gap cube
  have lp := zero_lt_one.trans_le hl
  have ep := zero_lt_one.trans_le he
  have pos : 0 ≤ P.waste ^ 3 / L := by positivity
  obtain ⟨low, many, raw⟩ := first P hl he ha hb one ab pair
    (gap.trans (mul_le_mul_of_nonneg_right (min_le_left ..) lp.le))
  rcases le_total (1 / 2048 : ℝ) b with large | tiny
  · have le : P.waste / b ≤ 2048 * P.waste := (div_le_iff₀ hb).mpr
      (by linarith [mul_le_mul_of_nonneg_right large ep.le])
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (add_nonneg ep.le pos))
    linarith only [raw, mul_le_mul_of_nonneg_left le hB.le, mul_nonneg hB.le pos]
  have zu : z ≤ u := (min_le_right ..).trans (min_le_left ..)
  have zb : z ≤ u / (2 * B) := (min_le_right ..).trans (min_le_right ..)
  have small : a ^ 2 * L ^ 2 ≤ u * L := by
    linarith only [raw, mul_le_mul_of_nonneg_left (add_le_add gap cube) hB.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 2 * B)).mp zb) lp.le]
  apply (second P hl he ha hb low tiny pair many
    (gap.trans (mul_le_mul_of_nonneg_right zu lp.le)) small).trans
  exact mul_le_mul (le_max_right ..) (le_add_of_nonneg_right pos) ep.le
    (hJ.le.trans (le_max_right ..))

end SquarePacking.WastedSpace.NonintegerOptima
