module

public import SquarePacking.WastedSpace.TiltScales.Simultaneous
public import SquarePacking.WastedSpace.TiltCounts
public import SquarePacking.WastedSpace.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separating the least inclination from two populated intervals
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

/-- In an efficient packing at least one tile is within O(1/√L) of upright.
This has no fractional-part or orientation restriction. -/
theorem nearly_upright_tile {C : ℝ} (hC : 0 < C) :
    ∃ B > (0 : ℝ), ∃ X > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 3 →
      ∃ i, (P.tile i).inclination * Real.sqrt L ≤ B := by
  obtain ⟨D, hD, tail⟩ := tiltTail_bound
  obtain ⟨A, hA, η, hη, energy⟩ := exists_diagonal_energy_bound
  let U := max 1 C
  have hu : 1 ≤ U := le_max_left ..
  have up := zero_lt_one.trans_le hu
  let Q := A * (1 + C + C ^ 2)
  have hQ : 0 < Q := by unfold Q; positivity
  let X := max 1 (max (1 / η) (2 * (C + D * U ^ 2)))
  refine ⟨Real.sqrt (2 * Q + 1), by positivity, X, lt_max_of_lt_left one_pos, ?_⟩
  intro L n P x hl large waste
  obtain ⟨hx, large⟩ := max_le_iff.mp large
  obtain ⟨width, size⟩ := max_le_iff.mp large
  have xp := zero_lt_one.trans_le hx
  have lp := zero_lt_one.trans_le hl
  have hL : L = x ^ 5 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  have he := P.waste_nonneg lp.le lp.le
  let s := 1 / x
  have hs : 0 < s := by unfold s; positivity
  have small : s ≤ η := (div_le_iff₀ xp).mpr (by linarith only [(div_le_iff₀ hη).mp width])
  have bound : P.smallAngleEnergy (s ^ 2) ≤ Q * L := by
    apply (energy lp lp P hs small).trans
    calc
      _ ≤ A * (x ^ 5 + C * x ^ 3 / s ^ 2 + s * (C * x ^ 3) ^ 2) := by
        gcongr
        exact one_le_pow₀ hx
      _ = Q * L := by rw [hL]; dsimp [Q, s]; field_simp
  have count : (P.tiltTail (s ^ 2) : ℝ) ≤ D * U ^ 2 * x ^ 9 := by
    have q := tail lp lp P (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hx (n := 3)))
      (waste.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))) hs
      (by rw [show U * x ^ 3 * s ^ 3 = U by dsimp [s]; field_simp]; exact hu)
    apply le_of_mul_le_mul_right _ (pow_pos hs 3)
    apply q.trans_eq
    dsimp [s]
    field_simp
  have many : L ^ 2 ≤ 2 * ((n : ℝ) - P.tiltTail (s ^ 2)) := by
    have few : P.waste ≤ C * x ^ 9 :=
      waste.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hC.le)
    rw [Packing.waste, Fintype.card_fin, hL] at few
    rw [show L ^ 2 = (x ^ 5) ^ 2 by rw [hL]]
    linarith only [few, count, mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ x ^ 9)]
  let a := Real.sqrt (2 * Q + 1) / Real.sqrt L
  by_contra! high
  have all : P.tiltTail a = n := by
    have le (i) : a ≤ (P.tile i).inclination :=
      (div_le_iff₀ (Real.sqrt_pos.mpr lp)).mpr (high i).le
    simp [Packing.tiltTail, le]
  have step := P.tiltTail_step (show 0 ≤ a by unfold a; positivity) (s ^ 2)
  rw [all] at step
  have eq : L ^ 2 * a ^ 2 = L * (2 * Q + 1) := by
    rw [show a ^ 2 = (2 * Q + 1) / L by
      unfold a
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt lp.le]]
    field_simp
  linarith only [lp, eq, step, bound, mul_le_mul_of_nonneg_right many (sq_nonneg a)]

namespace TiltScales

theorem tile_in_band {L a b : ℝ} {n : ℕ} {P : Packing (Fin n) L L}
    (pos : 0 < (P.tiltBand a b : ℝ)) :
    ∃ i, a < (P.tile i).inclination ∧ (P.tile i).inclination ≤ b := by
  have h : 0 < P.tiltBand a b := by exact_mod_cast pos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Once three distinct inclinations occur, a three-orientation packing
has a unique signed orientation at each of them. -/
theorem split_three_orientations {L : ℝ} {n : ℕ} {P : Packing (Fin n) L L}
    (h : P.UsesAtMost 3) {i j k : Fin n}
    (ij : (P.tile i).inclination < (P.tile j).inclination)
    (jk : (P.tile j).inclination < (P.tile k).inclination) :
    ∀ r, orientation (P.tile r).angle = orientation (P.tile i).angle ∨
      orientation (P.tile r).angle = orientation (P.tile j).angle ∨
      orientation (P.tile r).angle = orientation (P.tile k).angle := by
  classical
  obtain ⟨S, card, cover⟩ := h
  let o (m) := orientation (P.tile m).angle
  have ne {r s} (h : (P.tile r).inclination < (P.tile s).inclination) : o s ≠ o r :=
    fun e => h.ne' (Chords.same_inclination e)
  let T := (S.erase (o i)).erase (o j)
  have jmem : o j ∈ S.erase (o i) := Finset.mem_erase.mpr ⟨ne ij, cover j⟩
  have small : T.card ≤ 1 := by
    have f : (S.erase (o i)).card + 1 = S.card := Finset.card_erase_add_one (cover i)
    have g : T.card + 1 = (S.erase (o i)).card := Finset.card_erase_add_one jmem
    omega
  intro r
  by_cases hi : o r = o i
  · exact Or.inl hi
  by_cases hj : o r = o j
  · exact Or.inr (Or.inl hj)
  exact Or.inr (Or.inr (Finset.card_le_one.mp small _
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, cover r⟩⟩) _
    (Finset.mem_erase.mpr ⟨ne jk, Finset.mem_erase.mpr ⟨ne (ij.trans jk), cover k⟩⟩)))

/-- Separate a nearly upright tile from any fixed multiple of L^(-2/5). -/
theorem below_first_band {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∃ X > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 3 →
      ∃ i, (P.tile i).inclination * Real.sqrt L ≤ B ∧ (P.tile i).inclination ≤ a / x ^ 2 := by
  obtain ⟨B, hB, X₁, h₁, near⟩ := nearly_upright_tile hC
  refine ⟨B, hB, max X₁ (B ^ 2 / a ^ 2), lt_max_of_lt_left h₁, ?_⟩
  intro L n P x hl large waste
  obtain ⟨left, gap⟩ := max_le_iff.mp large
  obtain ⟨i, hi⟩ := near P hl left waste
  refine ⟨i, hi, ?_⟩
  have xp := h₁.trans_le left
  have lp := zero_lt_one.trans_le hl
  have hL : L = x ^ 5 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  have low := (pow_le_pow_left₀
    (mul_nonneg (P.tile i).inclination_nonneg (Real.sqrt_nonneg L)) hi 2).trans
      ((div_le_iff₀ (pow_pos ha 2)).mp gap)
  rw [mul_pow, Real.sq_sqrt lp.le] at low
  conv_lhs at low => rhs; rw [hL]
  rw [le_div_iff₀ (pow_pos xp 2)]
  apply le_of_sq_le_sq _ ha.le
  apply le_of_mul_le_mul_left _ xp
  linarith only [low]

/-- For large L the nearly upright tile lies below both populated intervals. -/
theorem separated_populations {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ B a b u v d X : ℝ, 0 < B ∧ 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < d ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 3 →
      (∃ i, (P.tile i).inclination * Real.sqrt L ≤ B ∧ (P.tile i).inclination ≤ a / x ^ 2) ∧
      b / x ^ 2 < u / x ∧
      d * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
      d * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨a, b, u, v, d, X₂, ha, hab, hu, huv, hd, _, pair⟩ :=
    simultaneous_tilt_populations hC hδ
  obtain ⟨B, hB, X₁, h₁, near⟩ := below_first_band hC ha
  refine ⟨B, a, b, u, v, d, max X₁ X₂, hB, ha, hab, hu, huv, hd, lt_max_of_lt_left h₁, ?_⟩
  intro L n P x hl large dist waste
  obtain ⟨left,right⟩ := max_le_iff.mp large
  exact ⟨near P hl left waste,pair P hl right dist waste⟩

end TiltScales

end SquarePacking.WastedSpace
