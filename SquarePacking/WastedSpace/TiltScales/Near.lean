module

public import SquarePacking.WastedSpace.TiltScales.AboveGrid
public import SquarePacking.WastedSpace.TiltScales.OffSlit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both tilt populations, uniformly above an integer
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

private theorem near_regime {r x C η L : ℝ} {k : ℕ}
    (hr : 0 < r) (hx : 1 ≤ x) (eq : L = x ^ 5) (hL : (k : ℝ) ≤ L)
    (near : r * x ^ 2 ≤ C) (hη : 0 < η)
    (large : max (C / η) (C ^ 3 / η) ≤ x) :
    r ≤ η ∧ (k : ℝ) * r ^ 3 ≤ η := by
  obtain ⟨size, size'⟩ := max_le_iff.mp large
  have xp := zero_lt_one.trans_le hx
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos xp 2)
    linarith only [near, (div_le_iff₀ hη).mp (size.trans (le_self_pow₀ hx (n := 2) (by decide)))]
  · apply le_of_mul_le_mul_right _ xp
    rw [eq] at hL
    linarith only [pow_le_pow_left₀ (by positivity) near 3, (div_le_iff₀ hη).mp size',
      mul_le_mul_of_nonneg_right hL (show 0 ≤ r ^ 3 * x by positivity)]

private theorem gain_of_slit {k n : ℕ} {r C d : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hn : k ^ 2 < n) (P : Packing (Fin n) (k + r) (k + r))
    (near : r * (((k : ℝ) + r) ^ (1 / 5 : ℝ)) ^ 2 ≤ C)
    (pay : d ≤ r ^ (3 / 2 : ℝ) * AboveInt.nonSlitWaste P r) :
    d / (2 * C ^ (5 / 2 : ℝ)) * ((k : ℝ) + r) * r ≤
      (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 2 := by
  have lp : 0 < (k : ℝ) + r := by positivity
  have h := Real.rpow_le_rpow (by positivity) near (by norm_num : (0 : ℝ) ≤ 5/2)
  rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul_natCast lp.le,
    ← Real.rpow_mul lp.le, show (1 / 5 : ℝ) * ↑(2 : ℕ) * (5 / 2) = 1 by norm_num,
    Real.rpow_one, show r ^ (5 / 2 : ℝ) = r ^ (3 / 2 : ℝ) * r by
      rw [← Real.rpow_add_one hr.ne']; norm_num] at h
  have m : (k : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have q : ((k : ℝ) + r) * r * d ≤ C ^ (5 / 2 : ℝ) * AboveInt.nonSlitWaste P r := by
    have g := mul_le_mul_of_nonneg_right h
      (show 0 ≤ AboveInt.nonSlitWaste P r from ENNReal.toReal_nonneg)
    linarith only [g, mul_le_mul_of_nonneg_left pay (mul_pos lp hr).le]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [q,mul_le_mul_of_nonneg_left m (Real.rpow_pos_of_pos hC (5 / 2 : ℝ)).le,
    Real.rpow_pos_of_pos hC (5 / 2 : ℝ)]

end SquarePacking.WastedSpace.TiltScales

namespace SquarePacking.WastedSpace

open TiltScales

/-- Corollary 9. As long as the packing beats the grid, the same two
intervals work all the way down to the first extra tile. -/
theorem uniform_tilt_populations_above_grid {C : ℝ} (hC : 0 < C) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let L := (k : ℝ) + r
      let x := L ^ (1 / 5 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 3 →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨η,hη,slit⟩ := off_slit_obstruction
  let δ := min (1 / 2) (η / (2 * C ^ (5 / 2 : ℝ)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a, b, u, v, c, X, ha, hab, hu, huv, hc, _, pair⟩ :=
    tilt_populations_of_grid_gain hC hδ
  let X' := max (max 1 X) (max (C / η) (C ^ 3 / η))
  refine ⟨a, b, u, v, c, X', ha, hab, hu, huv, hc, lt_max_of_lt_left
    (lt_max_of_lt_left one_pos), ?_⟩
  intro k n r hk hn hr half P L x large waste
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨hx, ready⟩ := max_le_iff.mp first
  have lp : 0 < L := by unfold L; positivity
  have eq : L = x ^ 5 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  have counts := pair hk hr half P ready waste
  by_cases low : P.waste ≤ L * r
  · refine counts (le_trans ?_ (grid_surplus hk hr half P low))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) lp.le) hr.le
  have near : r * x ^ 2 < C := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x ^ 3 by positivity)
    have z := (lt_of_not_ge low).trans_le waste
    rw [eq] at z
    linarith only [z]
  obtain ⟨tiny, reg⟩ := near_regime hr hx eq (le_add_of_nonneg_right hr.le :
    (k : ℝ) ≤ L) near.le hη last
  have enough := slit hk hn hr tiny reg P
  apply counts
  refine le_trans ?_ (gain_of_slit hr hC hn P near.le enough)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) lp.le) hr.le

private theorem band_mono {n : ℕ} {L a b c d : ℝ} (P : Packing (Fin n) L L)
    (lo : a ≤ c) (hi : d ≤ b) : P.tiltBand c d ≤ P.tiltBand a b := by
  apply Finset.card_le_card
  intro i h
  obtain ⟨m,h₁,h₂⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨m,lo.trans_lt h₁,h₂.trans hi⟩

/-- Theorem 8, with both the interval endpoints and the counts expressed
in k. No separate waste bound or restriction on orientations is required. -/
theorem one_extra_tilt_populations {C : ℝ} (hC : 0 < C) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < r →
      let x := (k : ℝ) ^ (1 / 5 : ℝ)
      X ≤ x → r ≤ C / x ^ 2 → ∀ P : Packing (Fin n) (k + r) (k + r),
        b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) := by
  obtain ⟨a,b,u,v,c,X,ha,hab,hu,huv,hc,hX,pair⟩ :=
    uniform_tilt_populations_above_grid (show 0 < 2*C by positivity)
  let Z := max (max 1 X) (max (2*C) (2*b/u+1))
  refine ⟨a/4,b,u/2,v,c,Z,by positivity,by linarith,by positivity,by linarith,hc,
    lt_max_of_lt_left (lt_max_of_lt_left one_pos),?_⟩
  intro k n r hk hn hr x large near P
  obtain ⟨⟨one,size⟩,gap,sep⟩ := max_le_iff.mp large |>.imp max_le_iff.mp max_le_iff.mp
  let y := ((k : ℝ)+r) ^ (1 / 5 : ℝ)
  have hₖ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have xp := zero_lt_one.trans_le one
  have xy : x ≤ y := Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right hr.le)
    (by norm_num)
  have yp := xp.trans_le xy
  have eq : x ^ 5 = (k:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    norm_num
  have z := (le_div_iff₀ (pow_pos xp 2)).mp near
  have half : r ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (pow_pos xp 2)
    linarith only [z,gap.trans (le_self_pow₀ one (n := 2) (by decide))]
  have ty : y ≤ 2*x := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,eq,show y^5 = (k:ℝ)+r by
      unfold y
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (k:ℝ)+r)]
      norm_num]
    linarith only [hₖ,half]
  have waste : P.waste ≤ 2*C*y^3 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xy 3)
      (by positivity : 0 ≤ 2*C))
    have card : (k:ℝ)^2+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    rw [Packing.waste,Fintype.card_fin]
    have h := mul_le_mul_of_nonneg_right z (pow_pos xp 3).le
    rw [mul_assoc,← pow_add,show 2+3 = (5:ℕ) by rfl,eq] at h
    linarith only [h,card,pow_le_one₀ hr.le (show r ≤ 1 by linarith) (n := 2)]
  obtain ⟨_,low,high⟩ := pair hk hn hr half P (size.trans xy) waste
  refine ⟨?_,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) xp]
    have lt := (div_lt_iff₀ hu).mp (show 2*b/u < x by linarith only [sep])
    linarith only [mul_lt_mul_of_pos_right lt xp]
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xy 9) hc.le).trans
    apply low.trans
    apply Nat.cast_le.mpr
    apply band_mono
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp.le ty 2) ha.le]
    · exact div_le_div_of_nonneg_left (ha.trans hab).le (by positivity)
        (pow_le_pow_left₀ xp.le xy 2)
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xy 6) hc.le).trans
    apply high.trans
    apply Nat.cast_le.mpr
    apply band_mono
    · rw [div_le_div_iff₀ xp yp]
      linarith only [mul_le_mul_of_nonneg_left ty hu.le]
    · exact div_le_div_of_nonneg_left (hu.trans huv).le xp xy

end SquarePacking.WastedSpace
