module

public import SquarePacking.WastedSpace.Staircase.Spacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One column angle for every end of both compressed bands -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

/-- The discrepancy between the common target height and the first
tilted column. This works for both R = q and R = q². -/
theorem column_height {q R : ℝ} (hq : 64 ≤ q) (hR : q ≤ R) :
    let W := 4 * R ^ 2
    let z := (1 + 1 / q) / R
    let c := (1 - z ^ 2) / (1 + z ^ 2)
    let s := 2 * z / (1 + z ^ 2)
    W + 1 - 17 / q ≤ (W + 9) * c + s ∧ (W + 9) * c + s ≤ W + 1 - 13 / q ∧ 8 / 9 < c ∧ 0 < s := by
  intro W z c s
  let t := 1 / q
  have qp : 0 < q := by linarith
  have rp : 0 < R := by linarith
  have tp : 0 < t := by unfold t; positivity
  have tsmall : t ≤ 1 / 64 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) hq)
  have zp : 0 < z := by unfold z; positivity
  have zt : z ≤ 9 / 8 * t := by
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 + 1 / q) qp hR
    refine h.trans ?_
    change (1 + t) / q ≤ _
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) tp.le
  have zs : z ^ 2 ≤ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
  have zt' : z ^ 2 ≤ t / 32 := by nlinarith
  have eq : (W + 1 - ((W + 9) * c + s)) * (1 + z ^ 2) =
      16 * t + 8 * t ^ 2 + 10 * z ^ 2 - 2 * z := by
    have h : R ^ 2 * z ^ 2 = (1 + t) ^ 2 := by
      rw [← mul_pow]
      unfold z t
      rw [mul_div_cancel₀ _ rp.ne']
    unfold W c s
    field_simp
    linarith only [h]
  have dh : 0 < 1 + z ^ 2 := by positivity
  have l : 13 * t ≤ W + 1 - ((W + 9) * c + s) := by
    apply le_of_mul_le_mul_right _ dh
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_right tsmall (sq_nonneg z), sq_nonneg t]
  have u : W + 1 - ((W + 9) * c + s) ≤ 17 * t := by
    apply le_of_mul_le_mul_right _ dh
    rw [eq]
    nlinarith [mul_nonneg tp.le (sq_nonneg z)]
  refine ⟨?_, ?_, ?_, by unfold s; positivity⟩
  · unfold t at u; rw [div_eq_mul_one_div (17 : ℝ)]; linarith
  · unfold t at l; rw [div_eq_mul_one_div (13 : ℝ)]; linarith
  · unfold c
    rw [lt_div_iff₀ dh]
    linarith

/-- The band length is short of its integral reference by ε. The
integer stack count J removes exactly 2(W+1)+4 units from that reference. -/
theorem end_width {q B J ε : ℝ} (W : ℝ) (hq : 64 ≤ q) (hB : 4 * q ≤ B)
    (hj : 0 ≤ J) (budget : q * J ≤ B ^ 2) (he : 0 ≤ ε) (short : ε ≤ 4 / B) :
    let μ := 4 * B / (B ^ 2 - 4)
    let h := B - 4 * B / (B ^ 2 + 4)
    let D := (B ^ 2 + 4) / (B ^ 2 - 4)
    let w := (J + 4 + 2 * (W + 1) - ε - μ * h - J * D) / 2
    W + 1 - 6 / q ≤ w ∧ w ≤ W + 1 ∧ w + μ * h < W + 6 := by
  intro μ h D w
  have qp : 0 < q := by linarith
  have bp : 256 ≤ B := by linarith
  have bp' : 0 < B := by linarith
  have bs : 256 * B ≤ B ^ 2 := by nlinarith
  have bs' : 0 < B ^ 2 - 4 := by linarith
  have b4 : 64 * q ≤ B ^ 4 - 16 := by nlinarith [sq_nonneg (B ^ 2 - 1)]
  have ht : μ * h = 4 + 64 / (B ^ 4 - 16) := by
    unfold μ h
    have hb : 0 < B ^ 4 - 16 := by linarith
    field_simp
    ring
  have hm : 4 ≤ μ * h := by
    rw [ht]
    have : 0 < B ^ 4 - 16 := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have hu : μ * h ≤ 4 + 1 / q := by
    rw [ht, add_le_add_iff_left, div_le_div_iff₀ (by linarith) qp]
    linarith
  have hl : ε ≤ 1 / q := short.trans ((div_le_div_iff₀ bp' qp).mpr (by linarith))
  have hd : J * D - J = J * 8 / (B ^ 2 - 4) := by unfold D; field_simp; ring
  have hs : J * D - J ≤ 10 / q := by
    rw [hd, div_le_div_iff₀ bs' qp]; linarith
  have hz : 0 ≤ J * D - J := by rw [hd]; positivity
  have ho : 1 / q < 1 := (div_lt_iff₀ qp).mpr (by linarith)
  unfold w
  constructor
  · rw [div_eq_mul_one_div (6 : ℝ)]
    rw [div_eq_mul_one_div (10 : ℝ)] at hs
    linarith
  constructor <;> linarith

/-- Choose the integer base level of an end column. The whole column
fits below the sampled ceiling, and the shortfall is less than 1 − c. -/
theorem column_rounding {W : ℤ} {c s Γ : ℝ} (hc : c < 1)
    (lo : (W + 9 : ℝ) * c + s ≤ Γ) (hi : Γ < W + 9 * c + s) :
    let J := ⌊(Γ - ((W : ℝ) + 9) * c - s) / (1 - c)⌋
    let H := (J : ℝ) + ((W : ℝ) + 9 - J) * c + s
    0 ≤ J ∧ J < W ∧ H ≤ Γ ∧ Γ - H < 1 - c := by
  intro J H
  have d := sub_pos.mpr hc
  have lower := (le_div_iff₀ d).mp (Int.floor_le ((Γ - ((W : ℝ) + 9) * c - s) / (1 - c)))
  have upper := (div_lt_iff₀ d).mp (Int.lt_floor_add_one ((Γ - ((W : ℝ) + 9) * c - s) / (1 - c)))
  unfold H J
  refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) d.le),
    Int.floor_lt.mpr ((div_lt_iff₀ d).mpr (by linarith)), ?_, ?_⟩ <;> linarith

end SquarePacking.WastedSpace.CompressionAngles
