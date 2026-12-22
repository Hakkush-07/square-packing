module

public import SquarePacking.WastedSpace.CompressionAngles.Count
public import SquarePacking.WastedSpace.CompressionAngles.Lift
public import SquarePacking.WastedSpace.Staircase.Height
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform loss bound for a staircase end -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- Use equally spaced slabs and stop before the last incomplete slab.
The clearance needed on the two sides together is at most m*p + 2. -/
theorem staircase_end (f : Frame) (W : ℕ) {h w c s : ℝ}
    (unit : c ^ 2 + s ^ 2 = 1) (cl : 8 / 9 < c) (cu : c < 1) (sp : 0 < s)
    (fit : (W + 9 : ℝ) * c + s ≤ W + 1)
    (hw : w ∈ Icc ((W : ℝ) + 1) (W + 1 + 1)) (rise : f.t * h ≤ 5)
    (room : (W + 9 : ℝ) * (s / c) ≤ h)
    {A : Set ℝ} (zero : 0 ∈ A) (ang : -Real.arccos c ∈ A) :
    Fits A (f.trapezoid w h) (f.area w h -
      (W * (s / c + 2) + h * (s + (1 - c)) + 5 + ((W + 9) * (s / c) + 2) * 7)) := by
  let p := s / c
  let d := 1 / c
  let m := W + 9
  have me : (m : ℝ) = (W : ℝ) + 9 := by simp [m]
  have cp : 0 < c := by linarith
  have pp : 0 < p := div_pos sp cp
  have dp : 0 < d := div_pos one_pos cp
  have du : d ≤ 2 := (div_le_iff₀ cp).mpr (by linarith)
  have pc : p * c = s := div_mul_cancel₀ _ cp.ne'
  have cd : c * d = 1 := mul_one_div_cancel cp.ne'
  have step : c + p * s = d := by
    apply mul_left_cancel₀ cp.ne'
    rw [cd]
    linear_combination unit + s * pc
  have ca : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) cu.le
  have sa : Real.sin (Real.arccos c) = s := by
    have nn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg c) (Real.arccos_le_pi c)
    apply (sq_eq_sq₀ nn sp.le).mp
    have sq := Real.cos_sq_add_sin_sq (Real.arccos c)
    rw [ca] at sq
    linarith
  have mp : m * p ≤ h := by rw [me]; exact room
  let I := ⌊(h - m * p) / d⌋₊
  have side : (I : ℝ) * d ≤ h - m * p :=
    (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr mp) dp.le))
  have gap : h - I * d ≤ m * p + 2 := by
    have g : (h - m * p) / d < I + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ dp).mp g]
  let g (i : ℕ) := w + f.t * (i * d)
  let b (i : ℕ) := (g i - m * c - s) / (1 - c)
  let J (i : ℕ) := ⌊b i⌋₊
  have dc := sub_pos.mpr cu
  have bj (i : ℕ) : 0 ≤ b i := by
    refine div_nonneg ?_ dc.le
    unfold g
    rw [me]
    linarith [hw.1, mul_nonneg f.ht.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) dp.le)]
  have floor (i : ℕ) : (J i : ℝ) ≤ b i := Nat.floor_le (bj i)
  have mono : Monotone J := by
    intro i j le
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le : (i : ℝ) ≤ j) dp.le
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ dc.le
    unfold g
    linarith only [mul_le_mul_of_nonneg_left l f.ht.le]
  have low (i : ℕ) (hi : i < I) : J i ≤ W := by
    have l : (i : ℝ) * d ≤ h := by
      have h1 : (i : ℝ) ≤ I := by exact_mod_cast hi.le
      linarith [mul_le_mul_of_nonneg_right h1 dp.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pp.le]
    apply (Nat.cast_le (α := ℝ)).mp
    refine (floor i).trans ((div_le_iff₀ dc).mpr ?_)
    unfold g
    rw [me]
    linarith [hw.2, mul_le_mul_of_nonneg_left l f.ht.le]
  have top (i : ℕ) (_ : i < I) :
      (J i : ℝ) + (m - (J i : ℝ)) * c + s ≤ g i := by
    have h := (le_div_iff₀ dc).mp (floor i)
    linarith only [h]
  let e : End := ⟨f, w, h, W, m, I, -Real.arccos c, c, s, p, d, 0, le_rfl, J,
    by rw [Real.cos_neg, ca], by rw [Real.sin_neg, sa], cp, cu, sp, pp, pc, step, cd,
    by linarith [hw.1], by unfold m; omega, by linarith only [side], mono, low, top⟩
  have close (i : ℕ) (_ : i < I) :
      g i ≤ (J i : ℝ) + (m - (J i : ℝ)) * c + s + (1 - c) := by
    have h : b i < J i + 1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ dc).mp h]
  apply (e.cost zero ang close).lower
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pp.le
  have uh : I * d ≤ h := by linarith only [nn, side]
  have slope : f.t * (I * d) ≤ 5 := (mul_le_mul_of_nonneg_left uh f.ht.le).trans rise
  have a := mul_le_mul_of_nonneg_right uh (add_nonneg sp.le dc.le)
  have t := mul_le_mul slope du dp.le (by norm_num)
  have z := mul_le_mul_of_nonneg_left (by linarith [hw.2] : w - W + f.t * h ≤ 7)
    (sub_nonneg.mpr uh)
  dsimp only [e]
  rw [me] at gap
  unfold p at *
  linarith only [a, t, z, gap]

end SquarePacking.WastedSpace.CompressionAngles
