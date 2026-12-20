module

public import SquarePacking.WastedSpace.OrientationThreshold.Test
public import SquarePacking.WastedSpace.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two distinct small orientations are necessary to beat the grid

Combine a tile detected by the column moment with the chord estimate.
If all other orientations were well separated from zero, the squared
inclination of the remaining direction would be too small.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open Chords

theorem waste_above {k n : ℕ} {ε : ℝ} (hn : k ^ 2 < n)
    (P : Packing (Fin n) (k + ε) (k + ε)) : P.waste ≤ 2 * ε * (k + ε) := by
  have cnt : (k:ℝ)^2 + 1 ≤ n := by exact_mod_cast (show k ^ 2+1 ≤ n from hn)
  rw [Packing.waste, Fintype.card_fin]
  linarith only [cnt,sq_nonneg ε]

theorem no_separation :
    ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {k n : ℕ} {ε θ b : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ η → ∀ P : Packing (Fin n) (k + ε) (k + ε), 0 < b → b ≤ 1 →
      (∀ i, |θ| ≤ (P.tile i).inclination) → separated P θ b → b ≤ B * ε := by
  obtain ⟨D,hD,η,hη,hit⟩ := intermediate_tile
  obtain ⟨d,hd,A,hA,estimate⟩ := separated_energy
  let B := max D (max (2/d) (200000000*A))
  refine ⟨B,lt_of_lt_of_le hD (le_max_left ..), min η 1,lt_min hη one_pos,?_⟩
  intro k n ε θ b hk hn he small P hb h1 least sep
  obtain ⟨i,lo,large⟩ := hit hk hn he (small.trans (min_le_left ..)) P
  have cost := waste_above hn P
  have hl : 1 ≤ (k:ℝ) + ε :=
    (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (le_add_of_nonneg_right he.le)
  have lp := zero_lt_one.trans_le hl
  by_contra! bad
  have db : D * ε < b := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left ..) he.le) bad
  have le : 2/d ≤ B := (le_max_left ..).trans (le_max_right ..)
  have u : 2*ε ≤ d*b := by
    have q := (mul_le_mul_of_nonneg_right le he.le).trans bad.le
    rw [div_mul_eq_mul_div,div_le_iff₀ hd] at q
    linarith
  have e := (estimate P hl hb h1 least sep
    (cost.trans (mul_le_mul_of_nonneg_right u lp.le))).1
  have align := (sep i).resolve_right (not_le_of_gt (lo.trans_lt db))
  have atMost : (P.tile i).inclination ≤ |θ| := by
    unfold aligned at align
    rw [UnitSquare.inclination_eq_orientationDist,orientationDist,align]
    simpa [orientationDist] using orientationDist_le_abs_sub θ 0
  have tiny : 1 / 100000000 < θ^2 * (k + ε) := by
    rw [← sq_abs, mul_comm]
    exact large.trans_le (mul_le_mul (le_add_of_nonneg_right he.le)
      (pow_le_pow_left₀ (P.tile i).inclination_nonneg atMost 2) (sq_nonneg _) lp.le)
  have coef : 200000000*A ≤ B := (le_max_right ..).trans (le_max_right ..)
  have low := (mul_le_mul_of_nonneg_right coef he.le).trans bad.le
  have up : θ^2 * ((k:ℝ) + ε)^2 * b ≤ A*P.waste := by
    rw [← mul_div_assoc,le_div_iff₀ hb] at e
    exact e
  linarith only [up, mul_le_mul_of_nonneg_left cost hA.le,
    mul_le_mul_of_nonneg_right low lp.le,
    mul_lt_mul_of_pos_right tiny (mul_pos lp hb)]

end SquarePacking.WastedSpace.OrientationThreshold

namespace SquarePacking.WastedSpace

open OrientationThreshold

/-- Regardless of the total number of orientations, two different
directions within O(ε) of upright must be present. -/
theorem extra_two_small_orientations :
    ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ η → ∀ P : Packing (Fin n) (k + ε) (k + ε),
      ∃ i j, orientation (P.tile i).angle ≠ orientation (P.tile j).angle ∧
        (P.tile i).inclination ≤ B * ε ∧ (P.tile j).inclination ≤ B * ε := by
  classical
  obtain ⟨B,hB,η,hη,bound⟩ := no_separation
  refine ⟨2*B, by positivity, min η (1/(2*B)),lt_min hη (by positivity),?_⟩
  intro k n ε hk hn he hs P
  let b := 2 * B * ε
  have bp : 0 < b := by unfold b; positivity
  have small : b ≤ 1 := by
    unfold b
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_right ..))
  have npos : 0 < n := (Nat.zero_le _).trans_lt hn
  have : Nonempty (Fin n) := ⟨⟨0,npos⟩⟩
  obtain ⟨i,_,minim⟩ := Finset.exists_min_image Finset.univ
    (fun i => (P.tile i).inclination) (by exact Finset.univ_nonempty_iff.mpr this)
  have least (j) : |(P.tile i).signedAngle| ≤ (P.tile j).inclination := by
    rw [UnitSquare.abs_signedAngle]; exact minim j (Finset.mem_univ _)
  by_contra! bad
  have sep : Chords.separated P (P.tile i).signedAngle b := by
    intro j
    rw [Chords.aligned,UnitSquare.orientation_signedAngle]
    rcases eq_or_ne (orientation (P.tile j).angle) (orientation (P.tile i).angle) with eq|ne
    · exact Or.inl eq
    right
    by_contra! ls
    exact (bad j i ne ls.le).not_ge ((minim j (Finset.mem_univ _)).trans ls.le)
  have h := bound hk hn he (hs.trans (min_le_left ..)) P bp small least sep
  unfold b at h
  linarith only [h,mul_pos hB he]

/-- With at most two orientations, the inclination bound applies to
every tile in a packing beating the grid. -/
theorem two_orientation_extra_tilt :
    ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ η → ∀ P : Packing (Fin n) (k + ε) (k + ε), P.UsesAtMost 2 →
      ∀ i, (P.tile i).inclination ≤ B * ε := by
  obtain ⟨B,hB,η,hη,bound⟩ := no_separation
  refine ⟨B,hB,η,hη,?_⟩
  intro k n ε hk hn he hs P h i
  obtain ⟨θ,b,hb,least,sep,cap⟩ := Chords.two_angles P h
  rcases lt_or_ge 0 b with bp|bp
  · exact (cap i).trans (bound hk hn he hs P bp hb least sep)
  exact (cap i).trans (bp.trans (mul_pos hB he).le)

theorem one_orientation_extra_lower :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} {L : ℝ}, 1 ≤ k → k ^ 2 < n →
      ∀ P : Packing (Fin n) L L, 0 ≤ L → P.UsesAtMost 1 → c ≤ L - k := by
  obtain ⟨B,hB,c,hc,need⟩ := extra_two_small_orientations
  refine ⟨c,hc,?_⟩
  rintro k n L hk hn P hl ⟨S,card,mem⟩
  have area : (n:ℝ) ≤ L * L := by simpa using P.card_le_area hl hl
  have pos : 0 < L - k := by
    by_contra! small
    have lt : (k:ℝ)^2 < n := by exact_mod_cast hn
    nlinarith
  by_contra! bad
  let ε := L - k
  have eq : L = (k:ℝ) + ε := by unfold ε; ring
  obtain ⟨i,j,ne,_⟩ := need hk hn pos bad.le (P.enlarge eq.le eq.le)
  exact ne (Finset.card_le_one.mp card _ (mem i) _ (mem j))

theorem one_orientation_extra_upper {k m : ℕ} (hm : m ≤ k) :
    ∃ P : Packing (Fin (k ^ 2 + m)) (k + 1) (k + 1), P.UsesAtMost 1 :=
  packing_of_le_orientationPackingNumber
    ((show k ^ 2 + m ≤ (k+1)^2 by nlinarith).trans
      (grid_le_orientationPackingNumber le_rfl (by simp)))

end SquarePacking.WastedSpace
