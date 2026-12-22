module

public import SquarePacking.WastedSpace.CompressionAngles.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing all four ends with common angles -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

namespace Tilt

variable {q : ℝ} {W : ℕ} (a : Tilt q W)

theorem end_supply {f : Frame} {h w : ℝ}
    (height : h ≤ q ^ 5) (long : 100 * q ^ 2 ≤ h)
    (slope : 4 ≤ f.t * q ^ 5) (rise : f.t * h ≤ 5)
    (lw : W + 1 - 6 / q ≤ w) (uw : w ≤ W + 1)
    {A : Set ℝ} {S : Finset ℝ} (z : 0 ∈ S) (ang : a.α ∈ S)
    (sub : (S : Set ℝ) ⊆ A) (extra : Real.arccos (1 - a.p) ∈ A) :
    EndSupply f w h q A S := by
  have hq := a.large
  have qp : 0 < q := by linarith
  have sq : 1 ≤ q ^ 2 := one_le_pow₀ (by linarith)
  let D := 4 * q ^ 2
  let m := W + 9
  have me : (m : ℝ) = (W : ℝ) + 9 := by simp [m]
  have mp : m * a.p ≤ 15 * q ^ 2 := by rw [me]; exact a.size
  have mn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) a.pp.le
  let I := ⌊(h - 2 * D - m * a.p) / a.d⌋₊
  have dp := a.dp
  have d2 := a.d2
  have cap : I * a.d ≤ h - 2 * D - m * a.p :=
    (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (by unfold D; linarith) dp.le))
  have near : h - 2 * D - m * a.p < I * a.d + 2 := by
    have t : (h - 2 * D - m * a.p) / a.d < I + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ dp).mp t]
  have many : 0 < I := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at near
    unfold D at near
    linarith
  let B := (w - m * a.c - a.s) / (1 - a.c)
  let P := a.period f
  let J (i : ℕ) := ⌊B + i / P⌋₊
  have dc := sub_pos.mpr a.cu
  have bp : 0 ≤ B := by
    apply div_nonneg _ dc.le
    rw [me]
    have lt := div_le_div_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 13) qp.le
    linarith [a.stop]
  have pp : 0 < P := a.period_pos f
  have mono : Monotone J := fun i j hij => Nat.floor_mono
    (add_le_add_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) pp.le) _)
  have eq (i : ℕ) : B + i / P = (w + f.t * (i * a.d) - m * a.c - a.s) / (1 - a.c) := by
    unfold B P period
    have t := f.ht
    field_simp
    ring
  have floor (i : ℕ) : (J i : ℝ) ≤ B + i / P := Nat.floor_le (by positivity)
  have low (i : ℕ) (hi : i < I) : J i ≤ W := by
    have l : (i : ℝ) * a.d ≤ h := by
      have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le : (i : ℝ) ≤ I) dp.le
      unfold D at cap
      linarith
    apply (Nat.cast_le (α := ℝ)).mp
    refine (floor i).trans ?_
    rw [eq, div_le_iff₀ dc, me]
    linarith [a.cl, a.sp, mul_le_mul_of_nonneg_left l f.ht.le]
  have top (i : ℕ) (_ : i < I) :
      (J i : ℝ) + (m - (J i : ℝ)) * a.c + a.s ≤ w + f.t * (i * a.d) := by
    have t := (floor i).trans_eq (eq i)
    linarith only [(le_div_iff₀ dc).mp t]
  have base : (W : ℝ) ≤ w := by
    linarith [(div_le_iff₀ qp).mpr (by linarith : (6 : ℝ) ≤ 1 * q)]
  let e : End := ⟨f, w, h, W, m, I, a.α, a.c, a.s, a.p, a.d, D, by unfold D; positivity, J,
    a.cos, a.sin, a.cp, a.cu, a.sp, a.pp, a.pc, a.step, a.cd, base, by unfold m; omega,
    by unfold D at *; linarith, mono, low, top⟩
  have first : (J 0 : ℝ) ≤ 20 * q ^ 3 := by
    refine (floor 0).trans ?_
    simp only [Nat.cast_zero, zero_div, add_zero]
    unfold B
    rw [me]; exact a.first_level w uw
  have close (i : ℕ) (_ : i < I) :
      w + f.t * (i * a.d) ≤ (J i : ℝ) + (m - (J i : ℝ)) * a.c + a.s + (1 - a.c) := by
    have t : B + i / P < J i + 1 := Nat.lt_floor_add_one _
    rw [eq] at t
    linarith only [(div_lt_iff₀ dc).mp t]
  have left : h - e.cut e.I ∈ Icc (4 * q ^ 2) (4 * q ^ 2 + 2) := by
    change h - (D + m * a.p + I * a.d) ∈ _
    unfold D at cap near ⊢
    constructor <;> linarith
  obtain ⟨positive, gap⟩ := a.correction f slope
  have ps : a.p ≤ 1 := by
    have t : 3 ≤ q ^ 2 := by nlinarith
    nlinarith [a.pu, a.pp]
  obtain ⟨g, gu⟩ := e.cut_exists pp bp (fun _ => rfl) many
    (by change e.cut e.I + 1 ≤ h; linarith [left.1]) d2 ps positive
  have limits : g.Limits q := by
    refine ⟨hq, a.scale, a.pl, a.pu, ?_, ?_, ?_, ?_⟩
    · rw [gu]; exact gap
    · change D + m * a.p + (0 : ℕ) * a.d - a.p * W ∈ _
      have t := mul_le_mul_of_nonneg_right (show (W : ℝ) ≤ m by linarith) a.pp.le
      unfold D
      push_cast
      constructor <;> linarith [mul_nonneg (Nat.cast_nonneg W) a.pp.le]
    · change h - g.F ∈ _
      constructor <;> linarith [g.hi, g.lo, left.1, left.2]
    · have tle : (g.N : ℝ) ≤ m := Nat.cast_le.mpr (g.nle.trans e.tall)
      change h - e.cut e.I + a.p * g.N ∈ _
      constructor <;> linarith [left.1, left.2, mul_le_mul_of_nonneg_right tle a.pp.le,
        mul_nonneg (Nat.cast_nonneg g.N) a.pp.le]
  apply g.bound limits z ang sub extra close first height _ rise uw a.slant d2.le
  change h - I * a.d ≤ 50 * q ^ 2
  unfold D at near
  linarith

end Tilt

end SquarePacking.WastedSpace.CompressionAngles
