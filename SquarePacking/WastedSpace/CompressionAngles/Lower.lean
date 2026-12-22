module

public import SquarePacking.WastedSpace.CompressionAngles.Low
public import SquarePacking.WastedSpace.CompressionAngles.Energy
public import SquarePacking.WastedSpace.TiltScales.Separated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict compression using three absolute inclinations -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.CompressionAngles

open Set

variable {s : Finset ℝ} {a b c d : ℝ}

theorem two (ha : a ∈ s) (hb : b ∈ s) (ab : a < b) : 2 ≤ s.card :=
  Finset.one_lt_card.mpr ⟨a, ha, b, hb, ab.ne⟩

theorem three (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : a < b) (bc : b < c) :
    3 ≤ s.card := by
  have h := two (Finset.mem_erase.mpr ⟨(ab.trans bc).ne, ha⟩)
    (Finset.mem_erase.mpr ⟨bc.ne, hb⟩) ab
  have eq := Finset.card_erase_add_one hc
  omega

theorem four (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (ab : a < b) (bc : b < c) (cd : c < d) : 4 ≤ s.card := by
  have h := three (Finset.mem_erase.mpr ⟨(ab.trans (bc.trans cd)).ne, ha⟩)
    (Finset.mem_erase.mpr ⟨(bc.trans cd).ne, hb⟩) (Finset.mem_erase.mpr ⟨cd.ne, hc⟩) ab bc
  have eq := Finset.card_erase_add_one hd
  omega

/-- With fewer than a small multiple of k^(2/5) deletions, even
horizontal compression alone forces four distinct absolute inclinations. -/
theorem obstruction :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k),
      P.StrictlyCompressed → P.waste ≤ c * (k : ℝ) ^ (2 / 5 : ℝ) →
      4 ≤ (Finset.univ.image fun i => (P.tile i).inclination).card := by
  obtain ⟨B, hB, lo⟩ := low_bands (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨D, hD, hi⟩ := separated
  let T := 1 + B ^ 2 + D
  have tp : 0 < T := by unfold T; positivity
  let scale (k : ℕ) := ((k : ℝ) / T) ^ (1 / 15 : ℝ)
  have large : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const tp)
  refine ⟨1 / T ^ (2 / 5 : ℝ), by positivity, ?_⟩
  filter_upwards [large.eventually lo, large.eventually hi,
    large.eventually (eventually_ge_atTop 1)] with k low high hx
  intro n P pack waste
  let x := scale k
  have xp : 0 < x := zero_lt_one.trans_le hx
  have eq : (k : ℝ) = T * x ^ 15 := by
    unfold x scale
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
  have hw : P.waste ≤ x ^ 6 := by
    apply waste.trans_eq
    unfold x scale
    rw [← Real.rpow_mul_natCast (by positivity), Real.div_rpow (by positivity) tp.le]
    norm_num
    ring
  have h1 : B ^ 2 * x ^ 15 < (k : ℝ) := by
    rw [eq]; exact mul_lt_mul_of_pos_right (by unfold T; linarith) (by positivity)
  have h2 : D * x ^ 15 < (k : ℝ) := by
    rw [eq]; exact mul_lt_mul_of_pos_right (by unfold T; nlinarith) (by positivity)
  have kp : 0 < (k : ℝ) := by rw [eq]; positivity
  obtain ⟨sep, many, count⟩ := low P h1 pack (by simpa using hw)
  obtain ⟨⟨i, il, ir⟩, j, jl⟩ := high P h2 pack hw
  obtain ⟨z, _, zr⟩ := TiltScales.tile_in_band (lt_of_lt_of_le (by positivity) many)
  have pos : 0 < (P.tiltBand (1 / (B * x ^ 10)) (B * x ^ 6 / k) : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos kp 2) count) (by positivity)
  obtain ⟨m, ml, mr⟩ := TiltScales.tile_in_band pos
  have gap : B * x ^ 6 / k ≤ 1 / x ^ 6 := by
    rw [div_le_div_iff₀ kp (by positivity)]
    have bp := zero_lt_one.trans_le hB
    have h := mul_le_mul (le_self_pow₀ hB (by decide : 2 ≠ 0))
      (pow_le_pow_right₀ hx (show 12 ≤ 15 by decide)) (by positivity) (sq_nonneg B)
    change B * x ^ 12 ≤ B ^ 2 * x ^ 15 at h
    linarith only [h, h1]
  apply four (a := (P.tile z).inclination) (b := (P.tile m).inclination)
    (c := (P.tile i).inclination) (d := (P.tile j).inclination) _ _ _ _
    ((zr.trans_lt sep).trans ml) ((mr.trans gap).trans_lt il) (ir.trans_lt jl)
  all_goals exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- From a square of any strictly smaller side, with either sign of
each of three inclinations allowed, to the deletion lower bound. -/
theorem three_inclinations :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → L < k → (Finset.univ.image fun i => (P.tile i).inclination).card ≤ 3 →
      c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n := by
  obtain ⟨c, hc, event⟩ := obstruction
  refine ⟨c, hc, ?_⟩
  filter_upwards [event] with k force
  intro L n P hl lt few
  by_contra! loss
  let Q : Packing (Fin n) k k := P.enlarge lt.le lt.le
  have pack : Q.StrictlyCompressed := by
    refine ⟨(L + k) / 2, by linarith, by linarith, fun i => ?_⟩
    exact (P.contained i).trans (Set.prod_mono (Icc_subset_Icc le_rfl (by linarith))
      (Icc_subset_Icc le_rfl lt.le))
  have count := force Q pack (by simpa only [Packing.waste, Fintype.card_fin, sq] using loss)
  exact (by decide : ¬4 ≤ (3 : ℕ)) (count.trans few)

theorem three_orientations :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → L < k → P.UsesAtMost 3 → c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n := by
  obtain ⟨c, hc, event⟩ := three_inclinations
  refine ⟨c, hc, ?_⟩
  filter_upwards [event] with k force
  rintro L n P hl lt ⟨S, card, cover⟩
  let f (θ : Real.Angle) := |θ.toReal| / 4
  refine force P hl lt ((Finset.card_le_card ?_).trans
    ((Finset.card_image_le (f := f)).trans card))
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem f (cover i)

end SquarePacking.WastedSpace.CompressionAngles
