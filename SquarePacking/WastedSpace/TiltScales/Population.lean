module

public import SquarePacking.WastedSpace.TiltScales.Moment
public import SquarePacking.WastedSpace.TiltCounts
public import SquarePacking.WastedSpace.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting tiles in the two orientations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

/-- Number of tiles in a given orientation modulo a quarter turn. -/
def Packing.orientationCount {n : ℕ} {a b : ℝ} (P : Packing (Fin n) a b)
    (α : Real.Angle) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => orientation (P.tile i).angle = α).card

end SquarePacking

namespace SquarePacking.WastedSpace.TiltScales

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

theorem split_orientations (h : P.UsesAtMost 2) {i j : Fin n}
    (lt : (P.tile i).inclination < (P.tile j).inclination) :
    ∀ k, orientation (P.tile k).angle = orientation (P.tile i).angle ∨
      orientation (P.tile k).angle = orientation (P.tile j).angle := by
  classical
  obtain ⟨S,card,mem⟩ := h
  have ne : orientation (P.tile j).angle ≠ orientation (P.tile i).angle :=
    fun eq => lt.ne' (Chords.same_inclination eq)
  have size := Finset.card_erase_add_one (mem i)
  have le : (S.erase (orientation (P.tile i).angle)).card ≤ 1 := by omega
  intro k
  by_cases hk : orientation (P.tile k).angle = orientation (P.tile i).angle
  · exact Or.inl hk
  exact Or.inr (Finset.card_le_one.mp le _ (Finset.mem_erase.mpr ⟨hk,mem k⟩)
    _ (Finset.mem_erase.mpr ⟨ne,mem j⟩))

/-- Between two distinct inclinations the tail counts precisely the second
orientation, and its angular energy is the full contribution away from the first. -/
theorem count_identities {i j : Fin n} {t : ℝ}
    (lt : (P.tile i).inclination < t) (le : t ≤ (P.tile j).inclination)
    (cover : ∀ k, orientation (P.tile k).angle = orientation (P.tile i).angle ∨
      orientation (P.tile k).angle = orientation (P.tile j).angle) :
    let N₁ := P.orientationCount (orientation (P.tile i).angle)
    let N₂ := P.orientationCount (orientation (P.tile j).angle)
    N₁ + N₂ = n ∧ P.tiltTail t = N₂ ∧
      otherEnergy P (P.tile i).inclination = N₂ * (P.tile j).inclination ^ 2 := by
  classical
  have ne : orientation (P.tile i).angle ≠ orientation (P.tile j).angle :=
    fun eq => (lt.trans_le le).ne (Chords.same_inclination eq)
  have high (k) : t ≤ (P.tile k).inclination ↔
      orientation (P.tile k).angle = orientation (P.tile j).angle := by
    rcases cover k with e | e
    · rw [Chords.same_inclination e,e]
      simp [lt.not_ge,ne]
    · rw [Chords.same_inclination e,e]
      simp [le]
  dsimp only [Packing.orientationCount]
  refine ⟨?_,?_,?_⟩
  · have eq (k) : orientation (P.tile k).angle = orientation (P.tile j).angle ↔
        ¬orientation (P.tile k).angle = orientation (P.tile i).angle := by
      rcases cover k with e | e
      · simp [e,ne]
      · simp [e,ne.symm]
    simp_rw [eq]
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
  · unfold Packing.tiltTail
    simp_rw [high]
  · rw [otherEnergy,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases cover k with e | e
    · simp [rest,Chords.same_inclination e,e,ne]
    · simp [rest,Chords.same_inclination e,e,(lt.trans_le le).ne']

theorem separate_scales {x c B a : ℝ} (hx : 0 < x) (hL : L = x ^ 3)
    (hc : 0 < c) (ha : 0 ≤ a) (large : B ^ 2 / c ^ 2 + 1 ≤ x)
    (small : a * Real.sqrt L ≤ B) :
    a < c / x ∧ a ^ 2 * L ≤ B ^ 2 := by
  have lp : 0 ≤ L := hL.ge.trans' (by positivity : 0 ≤ x ^ 3)
  have b := pow_le_pow_left₀ (by positivity) small 2
  rw [mul_pow,Real.sq_sqrt lp] at b
  refine ⟨(lt_div_iff₀ hx).mpr ?_,b⟩
  by_contra! le
  have q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le le 2) hx.le
  have z := (div_lt_iff₀ (sq_pos_of_pos hc)).mp (show B ^ 2 / c ^ 2 < x by linarith)
  rw [hL] at b
  linarith only [z,q,b]

/-- At x = L^(1/3), the waste costs O(x²) while the boundary forces
energy of order x³. Each tile of the larger tilt contributes O(1/x²). -/
theorem count_lower {x C δ B J E N b : ℝ}
    (hx : 1 ≤ x) (hL : L = x ^ 3) (hd : 0 < δ) (hB : 0 < B) (hJ : 0 < J)
    (large : 2 * J * (1 + C) / δ ≤ x) (waste : E ≤ C * x ^ 2)
    (nn : 0 ≤ N) (hb : 0 ≤ b) (up : b * x ≤ B)
    (defect : L * δ ≤ J * (1 + E + N * b ^ 2)) :
    δ / (2 * J * B ^ 2) * x ^ 5 ≤ N := by
  have xp := zero_lt_one.trans_le hx
  have e : 2 * J * (1 + E) ≤ L * δ := by
    have q := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp large) (sq_nonneg x)
    have w : 1 + E ≤ (1 + C) * x ^ 2 := by nlinarith
    rw [hL]
    linarith only [q,mul_le_mul_of_nonneg_left w hJ.le]
  have f : L * δ ≤ 2 * J * (N * b ^ 2) := by linarith only [defect,e]
  rw [hL] at f
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hb xp.le) up 2)
    (show 0 ≤ J * N by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg x),q]

theorem count_complement {x C c : ℝ} {N₁ N₂ : ℕ} (hl : 1 ≤ L) (hx : 1 ≤ x)
    (hc : 0 < c) (large : C / c ≤ x) (waste : P.waste ≤ C * x ^ 2)
    (sum : N₁ + N₂ = n) (lower : c * x ^ 5 ≤ N₂) :
    (N₂ : ℝ) ≤ L ^ 2 - N₁ ∧ L ^ 2 - N₁ ≤ 2 * N₂ := by
  have hL := zero_le_one.trans hl
  have he := P.waste_nonneg hL hL
  have w : P.waste ≤ N₂ := by
    apply waste.trans
    apply le_trans _ lower
    have q := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp large) (sq_nonneg x)
    linarith only [q,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 3 ≤ 5)) hc.le]
  simp only [Packing.waste,Fintype.card_fin,← sum,Nat.cast_add] at he w
  constructor <;> linarith only [he,w]

end SquarePacking.WastedSpace.TiltScales
