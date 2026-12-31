module

public import SquarePacking.SquareCovering.Profile.Schedule
public import SquarePacking.SquareCovering.Construction.UpperBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting the two scales from the envelope -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

variable {A L δ z d : ℝ}

/-- At the balancing choice of secondary scale, the two lower
constraints on `A` reduce to `d³ ≤ A` and `z d⁴ ≤ 1`. -/
theorem identities (stack : L * z = A) (pay : δ = z ^ 2 * (A * d ^ 2)) :
    L ^ 6 * δ ^ 3 = A ^ 9 * d ^ 6 ∧ L ^ 3 * δ ^ 2 = A ^ 5 * (z * d ^ 4) := by
  rw [pay, ← stack]
  constructor <;> ring

private theorem large_scale (hl : 10 ^ 80 ≤ L) (hp : 0 < A)
    (gap : 4 * A ≤ L * δ) (middle : L ^ 6 * δ ^ 3 ≤ A ^ 11) : 10 ^ 30 ≤ A := by
  have hL : 0 < L := by linarith only [hl]
  have v : L ^ 3 ≤ A ^ 8 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ 4 * A by positivity) gap 3) (pow_nonneg hL.le 3),
      middle,show 0 ≤ L ^ 3 * A ^ 3 by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hp.le
  linarith only [v,pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 80) hl 3]

private theorem choose (large : 10 ^ 30 ≤ A) (l : 0 < L) (stack : L * z = A)
    (gap : 4 * z ≤ δ) (zp : 0 < z) (dp : 0 < d) (pay : δ = z ^ 2 * (A * d ^ 2))
    (small : 10000 * A ^ 2 ≤ L) (mid : L ^ 6 * δ ^ 3 ≤ A ^ 11)
    (far : L ^ 3 * δ ^ 2 ≤ A ^ 5)
    (sharp : L ^ 6 * δ ^ 3 = A ^ 11 ∨ L ^ 3 * δ ^ 2 = A ^ 5) :
    ∃ a : Timing, a.z = z ∧ 1000000 ≤ d ∧ a.t * d ^ 2 = 1 ∧
      d ^ 3 ≤ A ∧ 10000 * A ≤ d ^ 4 := by
  have hp : 0 < A := by linarith only [large]
  obtain ⟨u,v⟩ := identities stack pay
  have m : d ^ 3 ≤ A := by
    apply (sq_le_sq₀ (by positivity) hp.le).mp
    apply le_of_mul_le_mul_left _ (pow_pos hp 9)
    linarith only [mid,u]
  have r : z * d ^ 4 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 5)
    linarith only [far,v]
  have size : 10000 * A ≤ d ^ 4 := by
    rcases sharp with e | e
    · have k : A ≤ d ^ 3 := by
        apply (sq_le_sq₀ hp.le (by positivity)).mp
        apply le_of_mul_le_mul_left _ (pow_pos hp 9)
        linarith only [e,u]
      have y : 10000 ≤ d := by
        apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) dp.le
        linarith only [k,large]
      linarith only [mul_le_mul y k hp.le (by positivity)]
    · have y : 1 ≤ z * d ^ 4 := by
        apply le_of_mul_le_mul_left _ (pow_pos hp 5)
        linarith only [e,v]
      apply le_of_mul_le_mul_left _ hp
      linarith only [small,mul_le_mul_of_nonneg_left y l.le,congrArg (· * d ^ 4) stack]
  have hd : 1000000 ≤ d := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) dp.le
    linarith only [large,size]
  let t := 1 / d ^ 2
  have ht : 0 < t := by unfold t; positivity
  have eq : t * d ^ 2 = 1 := div_mul_cancel₀ _ (by positivity)
  have tiny : t ≤ 1 / 1000000 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos dp)
    linarith only [eq,pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hd 2]
  have upper : z ≤ t ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos dp 4)
    linarith only [r,congrArg (· ^ 2) eq]
  have lower : 4 * t ^ 3 ≤ z := by
    have x : 4 ≤ z * A * d ^ 2 := by
      apply le_of_mul_le_mul_left _ zp
      linarith only [pay,gap]
    apply le_of_mul_le_mul_right _ (pow_pos dp 6)
    linarith only [x,congrArg (· ^ 3) eq,
      mul_le_mul_of_nonneg_right size (show 0 ≤ z * d ^ 2 by positivity),
      show 0 ≤ z * A * d ^ 2 by positivity]
  exact ⟨⟨t,z,ht,tiny,lower,upper⟩,rfl,hd,eq,m,size⟩

theorem upper (hl : 10 ^ 80 ≤ L) (de : δ = ⌈L⌉₊ - L) (hp : 0 < A)
    (mid : L ^ 6 * δ ^ 3 ≤ A ^ 11) (far : L ^ 3 * δ ^ 2 ≤ A ^ 5)
    (sharp : L ^ 6 * δ ^ 3 = A ^ 11 ∨ L ^ 3 * δ ^ 2 = A ^ 5) :
    excess ⊤ L ≤ 3000000000000 * A := by
  have hL : 1 ≤ L := by linarith only [hl]
  have l := zero_lt_one.trans_le hL
  rcases le_or_gt (L * δ) (4 * A) with grid | gap
  · linarith only [excess_le_grid_gap (b := ⊤) le_top hL, hp,
      show L * (⌈L⌉₊ - L) ≤ 4 * A by rwa [← de]]
  rcases le_or_gt L (10000 * A ^ 2) with big | small
  · have v := Construction.bound hL de (by positivity : 0 < 100 * A)
      (by linarith only [big]) (by linarith only [far,pow_pos hp 5])
    linarith only [v, hp, excess_le_of_budget (by norm_num : 1 ≤ (3 : ℕ∞)) le_top L]
  let z := A / L
  have zp : 0 < z := div_pos hp l
  have ze : L * z = A := mul_div_cancel₀ _ l.ne'
  have g : 4 * z ≤ δ := by
    apply le_of_mul_le_mul_left _ l
    linarith only [ze,gap]
  have pos : 0 < δ := by linarith only [g,zp]
  let d := √(δ / (z ^ 2 * A))
  have dp : 0 < d := by unfold d; positivity
  have pay : δ = z ^ 2 * (A * d ^ 2) := by
    unfold d
    rw [Real.sq_sqrt (by positivity),← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨a,e,hd,scale,size,short⟩ := choose (large_scale hl hp gap.le mid) l ze g zp dp pay
    small.le mid far sharp
  rw [← e] at g ze pay
  exact build hL de g hd scale size short ze pay

end SquarePacking.SquareCovering.Profile
