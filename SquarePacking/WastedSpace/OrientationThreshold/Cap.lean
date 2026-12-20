module

public import SquarePacking.WastedSpace.OrientationThreshold.Energy
public import SquarePacking.WastedSpace.OrientationThreshold.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A necessary maximum inclination with any number of orientations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

open OrientationThreshold GridTile

/-- In any packing beating the integer grid, b² k ε is bounded below
for every upper bound b on the inclinations. -/
theorem extra_inclination_lower :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ retentionThreshold → ∀ P : Packing (Fin n) (k + ε) (k + ε),
      ∀ b : ℝ, (∀ i, (P.tile i).inclination ≤ b) → c ≤ b ^ 2 * k * ε := by
  obtain ⟨H,hH,δ,hδ,count⟩ := count_bound
  refine ⟨min (δ^2 / 3) (min (δ/3) (1/(3*H))),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),?_⟩
  intro k n ε hk hn he ht P b cap
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hm : 1 ≤ m := by omega
  have km : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ml : (1:ℝ) ≤ m := by exact_mod_cast hm
  have le : ε ≤ (k:ℝ) := by unfold retentionThreshold at ht;linarith
  have e := P.waste_nonneg (by positivity) (by positivity)
  have eq : P.waste = 2*k*ε+ε^2-m := by
    rw [Packing.waste,Fintype.card_fin]
    push_cast
    ring
  have area : 1 ≤ 3*k*ε := by linarith only [ml,e,eq,mul_le_mul_of_nonneg_right le he.le]
  have waste : P.waste ≤ 3*k*ε := by linarith only [ml,eq,mul_le_mul_of_nonneg_right le he.le]
  have h : b^2*P.waste ≤ 3*(b^2*k*ε) := by
    linarith only [mul_le_mul_of_nonneg_left waste (sq_nonneg b)]
  rcases le_total δ b with big|small
  · apply le_trans (min_le_left ..)
    linarith only [pow_le_pow_left₀ hδ.le big 2,
      mul_le_mul_of_nonneg_left area (sq_nonneg b)]
  apply le_trans (min_le_right ..)
  rcases le_total δ (b^2*P.waste) with big|low
  · exact (min_le_left ..).trans (by linarith only [h,big])
  have hb : 0 < b := by
    by_contra! zero
    have bound (i) := (cap i).trans zero
    have one := (signed P hm he ht (fun i => (bound i).trans (he.le.trans ht))).1
    have z : displaced P = 0 := Finset.sum_eq_zero fun i _ => by
      rw [le_antisymm (bound i) (P.tile i).inclination_nonneg]
      norm_num
    linarith
  apply le_trans (min_le_right ..)
  rw [div_le_iff₀ (by positivity)]
  linarith only [count hk hm he ht hb small P low cap,mul_le_mul_of_nonneg_left h hH.le]

/-- A two-orientation packing with even one extra tile needs an
increment of order at least k^(-1 / 3), with both orientations free. -/
theorem two_orientation_first_lower :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} {L : ℝ}, 1 ≤ k → k ^ 2 < n →
      ∀ P : Packing (Fin n) L L, 0 ≤ L → P.UsesAtMost 2 →
        c * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤ L - k := by
  obtain ⟨B,hB,η,hη,tilt⟩ := two_orientation_extra_tilt
  obtain ⟨D,hD,lower⟩ := extra_inclination_lower
  let t := min η retentionThreshold
  have ht : 0 < t := lt_min hη (by norm_num [retentionThreshold])
  let c := min t (D / B^2)
  have hc : 0 < c := lt_min ht (by positivity)
  refine ⟨c,hc,?_⟩
  intro k n L hk hn P hl uses
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos := zero_lt_one.trans_le kp
  have area : (n:ℝ) ≤ L * L := by simpa using P.card_le_area hl hl
  have he : 0 < L - k := by
    by_contra! small
    have lt : (k:ℝ)^2 < n := by exact_mod_cast hn
    nlinarith
  rcases le_total t (L-k) with big|small
  · exact (mul_le_of_le_one_right hc.le
      (Real.rpow_le_one_of_one_le_of_nonpos kp (by norm_num))).trans
      ((min_le_left ..).trans big)
  have eq : L = (k:ℝ) + (L-k) := by ring
  let Q := P.enlarge eq.le eq.le
  have cap := tilt hk hn he (small.trans (min_le_left ..)) Q uses
  have h := lower hk hn he (small.trans (min_le_right ..)) Q _ cap
  have h1 : c ≤ 1 := (min_le_left ..).trans
    ((min_le_right ..).trans (by norm_num [retentionThreshold]))
  have h2 : c^3 * B^2 ≤ D := by
    have z : c^3 ≤ c := by simpa using pow_le_of_le_one hc.le h1 (by decide : (3:ℕ) ≠ 0)
    exact (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans
      ((le_div_iff₀ (sq_pos_of_pos hB)).mp (min_le_right ..))
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) he.le
  rw [mul_pow,← Real.rpow_mul_natCast pos.le,show (-(1 / 3):ℝ) * (3:ℕ) = -1 by norm_num,
    Real.rpow_neg_one,← div_eq_mul_inv,div_le_iff₀ pos]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hB)
  linarith only [h,h2]

end SquarePacking.WastedSpace
