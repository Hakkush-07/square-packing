module

public import SquarePacking.Covering.Arcs
import Mathlib.MeasureTheory.Integral.Prod

/-! # Connecting two intervals by two lengths of step

Use one block of each length. At their meeting point average the
two window bounds in the other variable, in either order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Sparse

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

private theorem shifted_mean {b : ℝ} (hb : 0 < b) (F : ℝ → ℝ) (X : ℝ) :
    windowMean F b X = (∫ z in Ioc 0 b, F (X + z)) / b := by
  have eq := intervalIntegral.integral_comp_add_left (a := 0) (b := b) F X
  rw [add_zero, intervalIntegral.integral_of_le hb.le] at eq
  rw [windowMean, eq]

/-- The comparison is valid for atomic measures. -/
theorem two_windows {b c A B X : ℝ} (hb : 0 < b) (hc : 0 < c)
    (one : ∀ z ∈ Ioc 0 c, windowMean (primitive ν) b (X + z) ≤ A)
    (two : ∀ y ∈ Ioc 0 b, B ≤ windowMean (primitive ν) c (X + y)) : B ≤ A := by
  let f := fun z y => primitive ν (X + z + y)
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 c)).prod (volume.restrict (Ioc 0 b))) := by
    apply (integrable_const (ν.real univ)).mono'
    · exact ((primitive_measurable ν).comp_measurable
        (show Measurable (fun p : ℝ × ℝ => X + p.1 + p.2) by fun_prop)).aestronglyMeasurable
    · apply ae_of_all
      intro p
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(primitive_bounds ν _).1, (primitive_bounds ν _).2.trans measureReal_nonneg⟩
  have upper : (∫ z in Ioc 0 c, ∫ y in Ioc 0 b, f z y) ≤ ∫ _ in Ioc 0 c, A * b := by
    refine integral_mono_ae hf.integral_prod_left (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have h := one z hz
    rw [shifted_mean hb] at h
    exact (div_le_iff₀ hb).mp h
  have lower : (∫ _ in Ioc 0 b, B * c) ≤ ∫ y in Ioc 0 b, ∫ z in Ioc 0 c, f z y := by
    refine integral_mono_ae (integrable_const _) hf.integral_prod_right ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h := two y hy
    rw [shifted_mean hc] at h
    simpa only [f, add_right_comm X y] using (le_div_iff₀ hc).mp h
  rw [integral_integral_swap hf] at upper
  have le := lower.trans upper
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
    sub_zero, max_eq_left hb.le, max_eq_left hc.le] at le
  apply le_of_mul_le_mul_right _ (mul_pos hb hc)
  linarith only [le]

def bridge (u : ℝ) := Real.sqrt u / 4

theorem bridge_bounds {u : ℝ} (hu : 0 < u) (sm : u ≤ 1 / 16) :
    0 < bridge u ∧ 16 * bridge u ^ 2 = u ∧ u / 4 ≤ bridge u ∧ bridge u ≤ 1 / 16 := by
  unfold bridge
  have sq := Real.sq_sqrt hu.le
  have rt : 0 < Real.sqrt u := by positivity
  have le : Real.sqrt u ≤ 1 / 4 := by nlinarith
  exact ⟨by positivity, by linarith, by nlinarith, by linarith⟩

/-- Use the integer part of a/t steps. Lengthen just enough of them
to leave less than u/4 of the prescribed displacement uncovered. -/
theorem crossing_counts {u t a : ℝ} (hu : 0 < u) (ht : 0 < t) (sq : 16 * t ^ 2 = u)
    (small : t ≤ 1 / 16) (lo : 1 ≤ a) (hi : a ≤ 2) :
    ∃ n k : ℕ, a - u / 4 ≤ n * t + k * (t + u / 4) ∧
      n * t + k * (t + u / 4) ≤ a ∧ ((n : ℝ) + k) * t ≤ 2 := by
  let q := ⌊a / t⌋₊
  have left : q * t ≤ a :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by linarith) ht.le))
  have right : a < ((q : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  let k := ⌊(a - q * t) / (u / 4)⌋₊
  have lb : k * (u / 4) ≤ a - q * t :=
    (le_div_iff₀ (by positivity : 0 < u / 4)).mp (Nat.floor_le (div_nonneg
      (sub_nonneg.mpr left) (by positivity)))
  have ub : a - q * t < ((k : ℝ) + 1) * (u / 4) :=
    (div_lt_iff₀ (by positivity : 0 < u / 4)).mp (Nat.lt_floor_add_one _)
  have kl : k * t ≤ 1 / 4 := by
    apply le_of_mul_le_mul_right _ ht
    rw [← sq] at lb
    linarith
  have kq : k ≤ q := (Nat.cast_le (α := ℝ)).mp
    (le_of_mul_le_mul_right (by linarith) ht)
  refine ⟨q - k, k, ?_⟩
  rw [Nat.cast_sub kq]
  constructor
  · linarith
  constructor <;> linarith

/-- Compare two full intervals even though the two steps have different
averaging widths. At the intermediate point use both windows. -/
theorem cross {E u X Y A B : ℝ} (he : 0 ≤ E) (hu : 0 < u) (small : u ≤ 1 / 16)
    (first : WindowStep (primitive ν) E (bridge u))
    (second : WindowStep (primitive ν) E (bridge u + u / 4))
    (left : ∀ z ∈ Icc X (X + u), primitive ν z ≤ A)
    (right : ∀ z ∈ Icc Y (Y + u), B ≤ primitive ν z) :
    B ≤ A + 32 * E / u := by
  let t := bridge u
  obtain ⟨ht, sq, gap, sm⟩ := bridge_bounds hu small
  let a := 1 + Int.fract (Y - X)
  have ha : 1 ≤ a := le_add_of_nonneg_right (Int.fract_nonneg _)
  have hi : a ≤ 2 := by unfold a; linarith [Int.fract_lt_one (Y - X)]
  obtain ⟨n, k, lo, up, size⟩ := crossing_counts hu ht sq sm ha hi
  obtain ⟨b, hb, wb, jump⟩ := first
  obtain ⟨c, hc, wc, step⟩ := second
  have width : b + c ≤ u / 2 := by nlinarith
  let x := X + u / 4
  let Z := x + n * t
  have upper : ∀ z ∈ Ioc 0 c, windowMean (primitive ν) b (Z + z) ≤ A + n * (E / t) := by
    intro z hz
    rw [show Z + z = x + z + n * t by unfold Z; ring]
    apply (Phase.iterate jump (x + z) n).trans
    apply add_le_add_left
    apply (primitive_phase ν).mean_le hb
    intro p hp
    apply left
    unfold x at *
    constructor <;> linarith [hz.1, hz.2, hp.1, hp.2]
  have lower : ∀ y ∈ Ioc 0 b, B - k * (E / (t + u / 4)) ≤ windowMean (primitive ν) c (Z + y) := by
    intro y hy
    refine sub_le_iff_le_add.mpr (le_trans ?_ (Phase.iterate step (Z + y) k))
    apply (primitive_phase ν).le_mean hc
    intro p hp
    let j := ⌊Y - X⌋ - 1
    have adj : X + a + j = Y := by
      unfold a j
      push_cast
      linarith only [Int.fract_add_floor (Y - X)]
    rw [← (primitive_phase ν).period.int_mul j p, mul_one]
    apply right
    unfold Z x t at *
    constructor <;> linarith [hy.1, hy.2, hp.1, hp.2]
  have cost : ((n : ℝ) + k) * (E / t) ≤ 32 * E / u := by
    change 16 * t ^ 2 = u at sq
    have pos : 0 < t := ht
    rw [← sq]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right size he]
  have cheap := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left he ht (show t ≤ t + u / 4 by linarith))
    (Nat.cast_nonneg (α := ℝ) k)
  linarith only [two_windows hb hc upper lower, cheap, cost]

end SquarePacking.Covering.Sparse
