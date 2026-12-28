module

public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Strips
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A rational first tilt and a uniform roof -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

/-- R = b − 1 / 10 makes the width strictly less than b. -/
private theorem scale_bounds {b t : ℝ} (big : 12 ≤ t)
    (bl : 2 / 3 * t ^ 3 ≤ b) (bu : b ≤ 2 / 3 * t ^ 3 + 1) :
    let R := b - 0.1
    let D := R ^ 2 - 1
    let z := 2 * R / D
    0 < R ∧ 0.444 * t ^ 6 ≤ D ∧ 0 < D ∧ 2 ≤ b * z ∧ 2.996 ≤ z * t ^ 3 ∧ z * t ^ 3 ≤ 3.001 ∧
      z * b + (2 * t ^ 5 + 0.2) / D ≤ 2 + 4.52 * (1 / t) ∧ z * b ≤ 2 + 2.26 * (1 / t) := by
  intro R D z
  have tp : 0 < t := by linarith
  have s := pow_le_pow_left₀ (by norm_num) big 2
  have u := pow_le_pow_left₀ (by norm_num) big 3
  have e : b = R + 0.1 := by unfold R; ring
  have rl : 0.6666 * t ^ 3 ≤ R := by linarith
  have bh : b ≤ 0.6673 * t ^ 3 := by linarith
  have rp : 0 < R := by linarith
  have dl : 0.444 * t ^ 6 ≤ D := by
    unfold D
    linarith only [pow_le_pow_left₀ (by positivity) rl 2,
      pow_le_pow_left₀ (by norm_num) big 6]
  have dp : 0 < D := lt_of_lt_of_le (by positivity) dl
  have zp : 0 < z := by unfold z; positivity
  have ez : z * b * D = 2 * D + 0.2 * R + 2 := by
    rw [mul_right_comm, show z * D = 2 * R from div_mul_cancel₀ _ dp.ne', e]
    unfold D
    ring
  have bz : 2 ≤ b * z := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [ez, rp]
  have buffer : 0.2 * R + 2.2 ≤ 0.006 * t ^ 5 := by
    linarith only [mul_le_mul_of_nonneg_right s (pow_nonneg tp.le 3), u, bh, e]
  refine ⟨rp, dl, dp, bz,?_,?_,?_,?_⟩
  · linarith only [bz, mul_le_mul_of_nonneg_right bh zp.le]
  · unfold z
    rw [div_mul_eq_mul_div, div_le_iff₀ dp]
    unfold D
    linarith only [mul_le_mul_of_nonneg_right rl rp.le,
      mul_le_mul_of_nonneg_left u rp.le, rl, u]
  · apply le_of_mul_le_mul_right _ (mul_pos dp tp)
    have e₁ : (2 * t ^ 5 + 0.2) / D * D = 2 * t ^ 5 + 0.2 := div_mul_cancel₀ _ dp.ne'
    linarith only [dl, congrArg (fun x => x * t) ez, congrArg (fun x => x * t) e₁,
      congrArg (fun x => x * D) (one_div_mul_cancel tp.ne'),
      mul_le_mul_of_nonneg_right buffer tp.le, pow_pos tp 6]
  · apply le_of_mul_le_mul_right _ (mul_pos dp tp)
    linarith only [dl, congrArg (fun x => x * t) ez, tp,
      congrArg (fun x => x * D) (one_div_mul_cancel tp.ne'),
      mul_le_mul_of_nonneg_right buffer tp.le, pow_pos tp 6]

/-- The pitch, common intercept and slopes are chosen on the longer strip. -/
theorem first {k b M : ℕ} {t : ℝ} (big : 12 ≤ t) (fifth : t ^ 5 = (k : ℝ))
    (bl : 2 / 3 * t ^ 3 ≤ b) (bu : (b : ℝ) ≤ 2 / 3 * t ^ 3 + 1)
    (ml : 2 / 3 * t ^ 2 ≤ M) (mu : (M : ℝ) ≤ 0.674 * t ^ 2) :
    ∃ S : Strip, S.b = b ∧ S.r = M - (2 + 2.26 * (1 / t)) ∧ S.w < b ∧
      M * ((b : ℝ) - S.w) ≤ 0.01 ∧ 2 ≤ b * S.z ∧ 2.996 ≤ S.z * t ^ 3 ∧ S.z * t ^ 3 ≤ 3.001 ∧
      S.r + S.z * S.w ≤ M ∧
      2 * S.r + S.z * S.w + (k - 2 * ((M : ℝ) - 1)) * S.pitch ≤ k - (b - S.w) := by
  let R := (b : ℝ) - 0.1
  let D := R ^ 2 - 1
  let z := 2 * R / D
  let c := D / (R ^ 2 + 1)
  let w := b * c + z * c
  let r := (M : ℝ) - (2 + 2.26 * (1 / t))
  obtain ⟨rp, dl, dp, bz, zl, zu, room, top⟩ := scale_bounds big bl bu
  change 0 < R at rp
  change 0 < D at dp
  have tp : 0 < t := by linarith
  have zp : 0 < z := by unfold z; positivity
  have cp : 0 < c := by unfold c; positivity
  have wp : 0 < w := add_pos_of_nonneg_of_pos (by positivity) (mul_pos zp cp)
  have eq : (b : ℝ) = R + 0.1 := by unfold R; ring
  have sub : (b : ℝ) - w = 0.2 / (R ^ 2 + 1) := by
    unfold w z c
    rw [eq]
    field_simp
    unfold D
    ring
  have unit : c ^ 2 + (z * c) ^ 2 = 1 := by
    unfold z c
    field_simp
    unfold D
    ring
  have sm : w < b := sub_pos.mp (sub.symm ▸ (by positivity : 0 < (0.2 : ℝ) / (R ^ 2 + 1)))
  have m : 3 ≤ (M : ℝ) := by linarith [pow_le_pow_left₀ (by norm_num) big 2]
  have nn : 0 ≤ r := by
    unfold r
    linarith [show 1 / t ≤ 1 / 12 by gcongr]
  let S : Strip := ⟨b, c, z, w, r, cp, zp, wp, nn, unit, rfl⟩
  have pitch : S.pitch = 1 + 2 / D := by
    change c + z * (z * c) = _
    unfold z c
    field_simp
    unfold D
    ring
  refine ⟨S, rfl, rfl, sm,?_, bz, zl, zu,?_,?_⟩
  · change M * ((b : ℝ) - w) ≤ _
    rw [sub, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    change 0.444 * t ^ 6 ≤ R ^ 2 - 1 at dl
    linarith only [mu, dl, mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) big 4) (sq_nonneg t)]
  · change r + z * w ≤ M
    unfold r
    change z * b ≤ _ at top
    linarith only [top, mul_lt_mul_of_pos_left sm zp]
  · rw [pitch]
    change 2 * r + z * w + (k - 2 * ((M : ℝ) - 1)) * (1 + 2 / D) ≤ k - (b - w)
    change z * b + (2 * t ^ 5 + 0.2) / D ≤ _ at room
    rw [fifth, add_div, mul_div_right_comm] at room
    have le : (b : ℝ) - w ≤ 0.2 / D := by
      rw [sub]
      exact div_le_div_of_nonneg_left (by norm_num) dp (by unfold D; linarith)
    unfold r
    linarith only [room, le, mul_lt_mul_of_pos_left sm zp,
      mul_nonneg (show 0 ≤ (M : ℝ) - 1 by linarith) (show 0 ≤ 2 / D by positivity)]

end SquarePacking.WastedSpace.CompressionAngles.Explicit
