module

public import SquarePacking.WastedSpace.TiltScales.Separated
public import SquarePacking.WastedSpace.TiltScales.Population
public import SquarePacking.WastedSpace.BoundedTilt.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How many tiles use each of three orientations?
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

namespace TiltScales

variable {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L)

private theorem sum_counts {i j k : Fin n}
    (ij : (P.tile i).inclination < (P.tile j).inclination)
    (jk : (P.tile j).inclination < (P.tile k).inclination)
    (cover : ∀ r, orientation (P.tile r).angle = orientation (P.tile i).angle ∨
      orientation (P.tile r).angle = orientation (P.tile j).angle ∨
      orientation (P.tile r).angle = orientation (P.tile k).angle) :
    P.orientationCount (orientation (P.tile i).angle) +
      P.orientationCount (orientation (P.tile j).angle) +
      P.orientationCount (orientation (P.tile k).angle) = n := by
  classical
  let o (r) := orientation (P.tile r).angle
  have ne {r s} (lt : (P.tile r).inclination < (P.tile s).inclination) : o r ≠ o s :=
    fun e => lt.ne (Chords.same_inclination e)
  have step (r) : (if o r = o i then 1 else 0) + (if o r = o j then 1 else 0) +
      (if o r = o k then 1 else 0) = (1 : ℕ) := by
    change ∀ t, o t = o i ∨ o t = o j ∨ o t = o k at cover
    rcases cover r with e | e | e
    · simp [e, ne ij, ne (ij.trans jk)]
    · simp [e, (ne ij).symm, ne jk]
    · simp [e, (ne (ij.trans jk)).symm, (ne jk).symm]
  have ss := congrArg (fun f : Fin n → ℕ => ∑ r, f r) (funext step)
  simpa [Packing.orientationCount, Finset.sum_add_distrib, ← Finset.sum_filter, o] using ss

private theorem band_count_le {a b : ℝ} {j : Fin n}
    (inside : ∀ r, a < (P.tile r).inclination → (P.tile r).inclination ≤ b →
      orientation (P.tile r).angle = orientation (P.tile j).angle) :
    P.tiltBand a b ≤ P.orientationCount (orientation (P.tile j).angle) := by
  classical
  apply Finset.card_le_card
  intro r hr
  obtain ⟨mem, lo, hi⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨mem, inside r lo hi⟩

private theorem count_energy_le {a : ℝ} (ha : 0 < a) {j : Fin n}
    (lo : a < (P.tile j).inclination) :
    P.orientationCount (orientation (P.tile j).angle) * a ^ 2 ≤ P.angularEnergy := by
  classical
  refine le_trans ?_ (P.tiltTail_le_energy ha.le)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro r hr
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨mem, lo.le.trans_eq (Chords.same_inclination eq).symm⟩

end TiltScales

open TiltScales

/-- Away from integer sides with waste O(L^(3/5)), three orientations
give counts L² − Θ(L^(9/5)), Θ(L^(9/5)), and between orders L^(6/5)
and L^(7/5), in order of increasing absolute inclination. -/
theorem three_orientation_population {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ X > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 3 → P.UsesAtMost 3 →
      ∃ i j k, (P.tile i).inclination < (P.tile j).inclination ∧
        (P.tile j).inclination < (P.tile k).inclination ∧
        (∀ r, orientation (P.tile r).angle = orientation (P.tile i).angle ∨
          orientation (P.tile r).angle = orientation (P.tile j).angle ∨
          orientation (P.tile r).angle = orientation (P.tile k).angle) ∧
        (P.tile i).inclination * Real.sqrt L ≤ B ∧
        c ≤ (P.tile j).inclination * x ^ 2 ∧ (P.tile j).inclination * x ^ 2 ≤ B ∧
        c ≤ (P.tile k).inclination * x ∧ (P.tile k).inclination * x ≤ B ∧
        let N₁ := P.orientationCount (orientation (P.tile i).angle)
        let N₂ := P.orientationCount (orientation (P.tile j).angle)
        let N₃ := P.orientationCount (orientation (P.tile k).angle)
        N₁ + N₂ + N₃ = n ∧ c * x ^ 9 ≤ N₂ ∧ (N₂ : ℝ) ≤ B * x ^ 9 ∧
          c * x ^ 6 ≤ N₃ ∧ (N₃ : ℝ) ≤ B * x ^ 7 ∧
          (N₂ : ℝ) ≤ L ^ 2 - N₁ ∧ L ^ 2 - N₁ ≤ 2 * N₂ := by
  obtain ⟨B, a, b, u, v, d, Y, hB, ha, hab, hu, huv, hd', _, pair⟩ :=
    separated_populations hC hd
  obtain ⟨A, hA, η, hη, energy⟩ := BoundedTilt.exists_energy_bound
  let Q := A * (C + v * C ^ 2)
  have hv := hu.trans huv
  have hQ : 0 < Q := by unfold Q; positivity
  let M := max (max B (max b v)) (max (Q / a ^ 2) (Q / u ^ 2))
  let X := max (max 1 Y) (max (v / η) ((C + Q / u ^ 2) / d))
  refine ⟨min (min a u) d, by positivity, M, lt_max_of_lt_left (lt_max_of_lt_left hB),
    X, lt_max_of_lt_left (lt_max_of_lt_left one_pos), ?_⟩
  intro L n P x hl large dist waste h
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨hx, ready⟩ := max_le_iff.mp first
  obtain ⟨cap, size⟩ := max_le_iff.mp last
  have xp := zero_lt_one.trans_le hx
  obtain ⟨⟨i, near, low⟩, sep, lower, upper⟩ := pair P hl ready dist waste
  obtain ⟨j, hj, hj'⟩ := tile_in_band (lt_of_lt_of_le (by positivity) lower)
  obtain ⟨k, hk, hk'⟩ := tile_in_band (lt_of_lt_of_le (by positivity) upper)
  have ij := low.trans_lt hj
  have jk := (hj'.trans sep.le).trans_lt hk
  have cover := split_three_orientations h ij jk
  have sum := sum_counts P ij jk cover
  let N₁ := P.orientationCount (orientation (P.tile i).angle)
  let N₂ := P.orientationCount (orientation (P.tile j).angle)
  let N₃ := P.orientationCount (orientation (P.tile k).angle)
  have n₂ : d * x ^ 9 ≤ N₂ := by
    refine lower.trans (Nat.cast_le.mpr (band_count_le P ?_))
    intro r lo hi
    rcases cover r with e | e | e
    · exact False.elim (lo.not_ge ((Chords.same_inclination e).le.trans low))
    · exact e
    · exact False.elim ((sep.trans hk).not_ge ((Chords.same_inclination e).ge.trans hi))
  have n₃ : d * x ^ 6 ≤ N₃ := by
    refine upper.trans (Nat.cast_le.mpr (band_count_le P ?_))
    intro r lo _
    rcases cover r with e | e | e
    · exact False.elim (lo.not_ge ((Chords.same_inclination e).le.trans
        (ij.le.trans (hj'.trans sep.le))))
    · exact False.elim (lo.not_ge ((Chords.same_inclination e).le.trans (hj'.trans sep.le)))
    · exact e
  have bound : P.angularEnergy ≤ Q * x ^ 5 := by
    have small : v / x ≤ η := (div_le_iff₀ xp).mpr (by linarith only [(div_le_iff₀ hη).mp cap])
    have angles (r) : (P.tile r).inclination ≤ v / x := by
      rcases cover r with e | e | e <;> rw [Chords.same_inclination e]
      · exact (ij.trans jk).le.trans hk'
      · exact jk.le.trans hk'
      · exact hk'
    have he := P.waste_nonneg (zero_le_one.trans hl) (zero_le_one.trans hl)
    apply (energy P hl (by positivity) small angles).trans
    calc
      _ ≤ A * (C * x ^ 5 + v / x * (C * x ^ 3) ^ 2) := by
        gcongr
        exact waste.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hC.le)
      _ = Q * x ^ 5 := by unfold Q; field_simp
  have up₂ : (N₂ : ℝ) ≤ Q / a ^ 2 * x ^ 9 := by
    apply le_of_mul_le_mul_right _ (show 0 < (a / x ^ 2) ^ 2 by positivity)
    apply ((count_energy_le P (by positivity) hj).trans bound).trans_eq
    field_simp
  have up₃ : (N₃ : ℝ) ≤ Q / u ^ 2 * x ^ 7 := by
    apply le_of_mul_le_mul_right _ (show 0 < (u / x) ^ 2 by positivity)
    apply ((count_energy_le P (by positivity) hk).trans bound).trans_eq
    field_simp
  have rest : P.waste + N₃ ≤ N₂ := by
    have small := (div_le_iff₀ hd').mp (size.trans (le_self_pow₀ hx (n := 2) (by decide)))
    have w := waste.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (show 3 ≤ 7 by decide)) hC.le)
    linarith only [n₂, w, up₃, mul_le_mul_of_nonneg_right small (pow_pos xp 7).le]
  have hn : (N₁ : ℝ) + N₂ + N₃ = n := by exact_mod_cast sum
  have he := P.waste_nonneg (zero_le_one.trans hl) (zero_le_one.trans hl)
  rw [Packing.waste, Fintype.card_fin] at he rest
  have maxes : max (max B (max b v)) (max (Q / a ^ 2) (Q / u ^ 2)) ≤ M := le_rfl
  simp only [max_le_iff] at maxes
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ := maxes
  refine ⟨i, j, k, ij, jk, cover, near.trans h₁,
    (min_le_of_left_le (min_le_left ..)).trans ((div_lt_iff₀ (pow_pos xp 2)).mp hj).le,
    ((le_div_iff₀ (pow_pos xp 2)).mp hj').trans h₂,
    (min_le_of_left_le (min_le_right ..)).trans ((div_lt_iff₀ xp).mp hk).le,
    ((le_div_iff₀ xp).mp hk').trans h₃, sum,
    (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_pos xp 9).le).trans n₂,
    up₂.trans (mul_le_mul_of_nonneg_right h₄ (pow_pos xp 9).le),
    (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_pos xp 6).le).trans n₃,
    up₃.trans (mul_le_mul_of_nonneg_right h₅ (pow_pos xp 7).le), ?_, ?_⟩
  · change (N₂ : ℝ) ≤ L ^ 2 - N₁
    linarith only [he, hn, Nat.cast_nonneg (α := ℝ) N₃]
  · change L ^ 2 - N₁ ≤ 2 * (N₂ : ℝ)
    linarith only [rest, hn]

end SquarePacking.WastedSpace
