module

public import SquarePacking.Deficiency.OpenList.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optimizing the cap scale on a single wall

The same three costs must work for every positive cap scale. Test just
above the candidate product L B to avoid dividing by H or assuming that
any of the costs are strictly positive. The scalar maximum used for open
lists proves the converse.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace SquarePacking.Deficiency.Wall

/-- The family obtained from the cap mesh on one wall. -/
def Tests (L B H Y : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    4 * Y * A * (1 - A * Real.sqrt A * OpenList.coefficient * H / (16 * Real.sqrt 8)) ≤
      L * B

variable {L B H Y : ℝ}

private theorem correction_sq {A : ℝ} (ha : 0 < A) (H : ℝ) :
    (A * Real.sqrt A * OpenList.coefficient * H / (16 * Real.sqrt 8)) ^ 2 =
      A ^ 3 * H ^ 2 * (108 / 3125 / 2048) := by
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le,
    OpenList.coefficient_sq, Real.sq_sqrt (by norm_num)]
  ring

private theorem test_above (hy : 0 < Y) (wall : Tests L B H Y)
    {W : ℝ} (hw : 0 < W) (above : L * B ≤ W) :
    2 ^ 17 * Y ^ 3 ≤ W ^ 3 * H ^ 2 := by
  let A := 5 * W / (12 * Y)
  have ha : 0 < A := by unfold A; positivity
  have scale : Y * A = 5 * W / 12 := by unfold A; field_simp
  have test := (wall A ha).trans above
  rw [mul_assoc 4 Y A, scale] at test
  have correction : 2 / 5 ≤
      A * Real.sqrt A * OpenList.coefficient * H / (16 * Real.sqrt 8) := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [test]
  have sq := pow_le_pow_left₀ (by norm_num) correction 2
  rw [correction_sq ha] at sq
  have paid := mul_le_mul_of_nonneg_left sq (pow_nonneg hy.le 3)
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, scale] at paid
  linarith only [paid]

/-- (O23) holds even if the costs were only known to be nonnegative. -/
theorem product_lower (hl : 0 ≤ L) (hb : 0 ≤ B) (hy : 0 < Y) (wall : Tests L B H Y) :
    2 ^ 17 * Y ^ 3 ≤ (L * B) ^ 3 * H ^ 2 := by
  have lim := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
    (L * B)).pow 3).mul_const (H ^ 2)
  rw [add_zero] at lim
  exact ge_of_tendsto lim (Eventually.of_forall fun n =>
    test_above hy wall (by positivity) (le_add_of_nonneg_right (by positivity)))

private theorem scalar_bound {s : ℝ} (ns : 0 ≤ s) (hs : s ≤ 1) :
    (1 - s) ^ 3 * s ^ 2 ≤ 108 / 3125 := by
  let r := Real.sqrt (1 - s)
  have e : r ^ 2 = 1 - s := Real.sq_sqrt (sub_nonneg.mpr hs)
  have bound := OpenList.scalar_max (Real.sqrt_nonneg (1 - s))
  change r ^ 3 * (1 - r ^ 2) ≤ _ at bound
  rw [e, sub_sub_cancel] at bound
  have nr : 0 ≤ r := Real.sqrt_nonneg _
  have sq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg nr 3) ns) bound 2
  rwa [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, e, OpenList.coefficient_sq] at sq

/-- The optimization loses nothing. The reverse implication is a statement
about scalar budgets and does not produce a geometric configuration. -/
theorem tests_iff_product (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H) (hy : 0 < Y) :
    Tests L B H Y ↔ 2 ^ 17 * Y ^ 3 ≤ (L * B) ^ 3 * H ^ 2 := by
  refine ⟨product_lower hl hb hy, ?_⟩
  intro product A ha
  have h₂ : 0 < H ^ 2 := by
    have pos := lt_of_lt_of_le (by positivity : 0 < 2 ^ 17 * Y ^ 3) product
    exact pos_of_mul_pos_right pos (by positivity)
  let s := A * Real.sqrt A * OpenList.coefficient * H / (16 * Real.sqrt 8)
  change 4 * Y * A * (1 - s) ≤ L * B
  rcases le_total 1 s with big | small
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr big)).trans
      (mul_nonneg hl hb)
  have ns : 0 ≤ s := by
    have := OpenList.coefficient_pos
    unfold s
    positivity
  have b := scalar_bound ns small
  have eq : s ^ 2 = A ^ 3 * H ^ 2 * (108 / 3125 / 2048) := correction_sq ha H
  rw [eq] at b
  apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr small))
    (mul_nonneg hl hb) (by decide : (3 : ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ h₂
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left b (pow_nonneg hy.le 3)]) product

end SquarePacking.Deficiency.Wall
