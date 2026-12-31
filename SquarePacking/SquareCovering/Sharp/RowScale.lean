module

public import SquarePacking.SquareCovering.Sharp.BadRows
import Mathlib.Tactic.Linarith

/-! # A wider stripe from the first angular moment alone -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Control Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {f : Point → ℝ} {A L δ q : ℝ}

/-- The averaging length is `⌈A/q²⌉`. Thus the first angular moment
suffices, without an improved estimate for individual tilt bands. -/
theorem row_scale (h : Control t L f) (c : Covers t (rect L L)) (hl : 1 ≤ L)
    (de : δ = ⌈L⌉₊ - L) (hq : 0 < q) (small : q ≤ 1)
    (large : 1 ≤ A) (cost : (n : ℝ) - L ^ 2 ≤ A) (total : (∫ p, f p) ≤ A)
    (linear : A ≤ q ^ 3 * δ * L) (cubic : 8 * A ^ 3 ≤ q ^ 5 * δ * L ^ 2) :
    ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≠ ⊤ ∧ volume.real B ≤ 50 * q * L ∧
      ∀ y ∈ Icc 0 L, y ∉ B → Integrable (fun x => f (x, y)) ∧ row f y ≤ q * δ ∧
        (∀ x, meshTilt t L (x, y) ≤ q * δ) ∧ (1 - 2 * q) * δ ≤ rowCost t L y := by
  have hp := zero_lt_one.trans_le hl
  have ha := zero_lt_one.trans_le large
  have hd : 0 < δ := pos_of_mul_pos_right (by linarith only [ha, linear] :
    0 < q ^ 3 * L * δ) (by positivity)
  have one : δ ≤ 1 := by linarith only [de, Nat.ceil_lt_add_one hp.le]
  let T := A / (q * L)
  let m := ⌈A / q ^ 2⌉₊
  let F := ∫ p, f p
  have ht : 0 < T := by unfold T; positivity
  have te : T * (q * L) = A := div_mul_cancel₀ _ (by positivity)
  have lo : A ≤ m * q ^ 2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have up : m * q ^ 2 ≤ 2 * A := by
    have v := Nat.ceil_lt_add_one (show 0 ≤ A / q ^ 2 by positivity)
    change (m : ℝ) < _ at v
    linarith only [mul_le_mul_of_nonneg_right v.le (sq_nonneg q),
      div_mul_cancel₀ A (show q ^ 2 ≠ 0 by positivity), pow_le_one₀ hq.le small (n := 2), large]
  have hm : 0 < (m : ℝ) := pos_of_mul_pos_left (ha.trans_le lo) (sq_nonneg _)
  have t : T ≤ q * δ := by
    apply le_of_mul_le_mul_right _ (mul_pos hq hp)
    linarith only [te, linear, mul_le_mul_of_nonneg_right
      (show q ^ 3 ≤ q ^ 2 from pow_le_pow_of_le_one hq.le small (by decide)) (mul_pos hd hp).le]
  have length : (m : ℝ) ≤ 2 * q * L := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
    linarith only [up, linear, mul_le_mul_of_nonneg_right one (mul_pos (pow_pos hq 3) hp).le]
  have drift : 4 * T ^ 2 * m ≤ q * δ := by
    apply le_of_mul_le_mul_right _ (show 0 < q ^ 4 * L ^ 2 by positivity)
    have e : T ^ 2 * (q ^ 2 * L ^ 2) = A ^ 2 := by linarith only [congrArg (· ^ 2) te]
    linarith only [cubic, congrArg (· * (m * q ^ 2)) e, mul_le_mul_of_nonneg_left up (sq_nonneg A)]
  have budget : F ≤ T * (q * L) := te.symm ▸ total
  obtain ⟨Z, mz, fz, z, good⟩ := discard_rows h c hp.le ht
  obtain ⟨Y, my, fy, ⟨b, y, pay⟩, test⟩ := bad_blocks h c hp de ht hm drift
  have smooth : 2 * δ * (4 / m) * (L * F + (n - L ^ 2)) ≤ 16 * q ^ 2 * δ * L := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hm]
    have w : L * F + (n - L ^ 2) ≤ 2 * L * A := by
      unfold F
      linarith only [cost, mul_le_mul_of_nonneg_left total hp.le,
        mul_le_mul_of_nonneg_right hl ha.le]
    linarith only [mul_le_mul_of_nonneg_left w hd.le,
      mul_le_mul_of_nonneg_left lo (mul_pos hd hp).le]
  have bill : 4 * T * m * F ≤ q ^ 2 * δ * L := by
    linarith only [mul_le_mul_of_nonneg_left budget (show 0 ≤ T * m by positivity),
      mul_le_mul_of_nonneg_right drift (mul_pos hq hp).le]
  have size : b ≤ 23 * q * L := by
    apply le_of_mul_le_mul_left _ (mul_pos hq hd)
    unfold F at bill smooth
    linarith only [pay, smooth, bill, cost, total, linear, mul_le_mul_of_nonneg_right
      (show q ^ 3 ≤ q ^ 2 from pow_le_pow_of_le_one hq.le small (by decide)) (mul_pos hd hp).le]
  refine ⟨Z ∪ Y, mz.union my, (measure_union_lt_top fz.lt_top fy.lt_top).ne, ?_, ?_⟩
  · have zv : volume.real Z ≤ q * L :=
      le_of_mul_le_mul_left (z.trans budget) ht
    have yv : F / T ≤ q * L := (div_le_iff₀' ht).mpr budget
    unfold F at yv
    linarith only [measureReal_union_le (μ := volume) Z Y, zv, y, yv, size, length]
  intro u hu keep
  obtain ⟨hi, low, bound⟩ := good u hu (fun m => keep (Or.inl m))
  exact ⟨hi, low.trans t, fun x => (bound x).trans t, test u hu (fun m => keep (Or.inr m)) bound⟩

end SquarePacking.SquareCovering.Sharp
