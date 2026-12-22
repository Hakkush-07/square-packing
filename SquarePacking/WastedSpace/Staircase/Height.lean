module

public import SquarePacking.WastedSpace.Staircase.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the angles from a prescribed height

With x² ≤ h ≤ x²+1, choose n = floor(h)+2. The polynomial for x tan θ
changes sign between 1 and 4. This avoids any asymptotic Taylor remainder.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

private theorem slope_exists {x h : ℝ} (hx : 4 ≤ x) (lo : x ^ 2 ≤ h) (hi : h ≤ x ^ 2 + 1) :
    ∃ (n : ℕ) (t : ℝ), 0 < t ∧ 5/4 ≤ t*x ∧ t*x ≤ 4 ∧
      h ^ 2 * (1 + t ^ 2) = (n + t) ^ 2 := by
  let n := ⌊h⌋₊ + 2
  have hp : 9 ≤ h := by nlinarith
  have h0 : 0 ≤ h := by linarith
  have xp : 0 < x := by linarith
  have nl : h + 1 ≤ n := by
    unfold n; push_cast; linarith [Nat.lt_floor_add_one h]
  have nh : (n : ℝ) ≤ h + 2 := by
    unfold n; push_cast; linarith [Nat.floor_le h0]
  let G (u : ℝ) := h ^ 2 * (x ^ 2 + u ^ 2) - (n * x + u) ^ 2
  have left : G (5 / 4) ≤ 0 := by
    have a : (h+1) * x ≤ n * x + 5 / 4 := by linarith [mul_le_mul_of_nonneg_right nl xp.le]
    have high : 25 * h ≤ 32 * x ^ 2 := by nlinarith
    unfold G
    linarith only [pow_le_pow_left₀ (by positivity) a 2, mul_le_mul_of_nonneg_left high h0,
      sq_nonneg x]
  have right : 0 ≤ G 4 := by
    have a : n * x + 4 ≤ (h+3) * x := by linarith [mul_le_mul_of_nonneg_right nh xp.le]
    unfold G
    linarith only [pow_le_pow_left₀ (by positivity) a 2, mul_le_mul_of_nonneg_left lo h0,
      mul_le_mul_of_nonneg_right hp (sq_nonneg x), sq_nonneg x]
  obtain ⟨u, hu, eq⟩ := intermediate_value_Icc (show (5 / 4 : ℝ) ≤ 4 by norm_num)
    (show ContinuousOn G (Icc (5 / 4) 4) by unfold G; fun_prop)
    (show (0 : ℝ) ∈ Icc (G (5 / 4)) (G 4)
      from ⟨left, right⟩)
  have up : 0 < u := by linarith [hu.1]
  refine ⟨n, u/x, by positivity, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ xp.ne']; exact hu.1
  · rw [div_mul_cancel₀ _ xp.ne']; exact hu.2
  · apply mul_right_cancel₀ (pow_ne_zero 2 xp.ne')
    have e := div_mul_cancel₀ u xp.ne'
    unfold G at eq
    calc
      _ = h ^ 2 * (x ^ 2 + (u / x * x) ^ 2) := by ring
      _ = (n * x + u / x * x) ^ 2 := by rw [e]; linarith
      _ = _ := by ring

/-- The choices of representatives fix the signs of both tilts. -/
def Frame.ofSlope (t : ℝ) (ht : 0 < t) (sm : t ≤ 1 / 1000000) : Frame :=
  { t := t
    β := -Real.arctan t
    γ := Real.arccos (1 - t)
    m := ⌈1/t⌉₊
    ht := ht
    small := sm
    cos_pos := by rw [Real.cos_neg]; exact Real.cos_arctan_pos t
    sin_eq := by rw [Real.sin_neg, Real.cos_neg, Real.sin_arctan, Real.cos_arctan]; ring
    cos_eq := Real.cos_arccos (by linarith) (by linarith)
    sin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    mlo := by rw [mul_comm]; exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
    size := by
      have b := Nat.ceil_lt_add_one (show 0 ≤ 1/t by positivity)
      have c := mul_lt_mul_of_pos_left b ht
      rw [mul_add, mul_one_div_cancel ht.ne'] at c
      have h : 2 * t ≤ Real.sin (Real.arccos (1 - t)) := by
        rw [Real.sin_arccos]
        apply (Real.le_sqrt (by positivity) (by nlinarith)).mpr
        nlinarith
      linarith }

/-- Realize a positive solution of the squared stack equation. The height and
the right hand side are nonnegative, so taking the square root is exact. -/
theorem principal_frame_of_slope {t h : ℝ} {n : ℕ} (ht : 0 < t) (sm : t ≤ 1 / 1000000)
    (hh : 0 ≤ h) (eq : h ^ 2 * (1 + t ^ 2) = (n + t) ^ 2) :
    ∃ f : Frame, f.t = t ∧ h * f.D = n + f.t ∧
      f.β = -Real.arctan f.t ∧ f.γ = Real.arccos (1 - f.t) := by
  let f := Frame.ofSlope t ht sm
  refine ⟨f,rfl,?_,rfl,rfl⟩
  have ds : f.D ^ 2 = 1 + f.t ^ 2 := by
    linear_combination f.D * f.Dformula + (1 + f.t ^ 2) * f.CD
  have lhs := mul_nonneg hh (zero_le_one.trans f.Dlo)
  have rhs : (0 : ℝ) < n + f.t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) f.ht
  have e : (h * f.D) ^ 2 = (n + f.t) ^ 2 := by rw [mul_pow,ds]; exact eq
  exact (sq_eq_sq₀ lhs rhs.le).mp e

theorem frame_of_slope {t h : ℝ} {n : ℕ} (ht : 0 < t) (sm : t ≤ 1 / 1000000)
    (hh : 0 ≤ h) (eq : h ^ 2 * (1 + t ^ 2) = (n + t) ^ 2) :
    ∃ f : Frame, f.t = t ∧ h * f.D = n + f.t := by
  obtain ⟨f,ft,height,-⟩ := principal_frame_of_slope ht sm hh eq
  exact ⟨f,ft,height⟩

/-- An actual frame satisfying the exact stack identity and a two-sided
bound on the small slope. -/
theorem exists_frame_strong {x h : ℝ} (hx : 4000000 ≤ x) (lo : x ^ 2 ≤ h) (hi : h ≤ x ^ 2 + 1) :
    ∃ (f : Frame) (n : ℕ), h * f.D = n + f.t ∧ 5 / 4 ≤ f.t * x ∧ f.t * x ≤ 4 ∧
      f.β = -Real.arctan f.t ∧ f.γ = Real.arccos (1 - f.t) := by
  obtain ⟨n,t,ht,l,u,eq⟩ := slope_exists (by linarith : 4 ≤ x) lo hi
  have sm : t ≤ 1 / 1000000 := by linarith [mul_le_mul_of_nonneg_left hx ht.le]
  obtain ⟨f,ft,height,angles⟩ := principal_frame_of_slope ht sm ((sq_nonneg x).trans lo) eq
  exact ⟨f,n,height,by rwa [ft],by rwa [ft],angles⟩

theorem exists_frame {x h : ℝ} (hx : 4000000 ≤ x) (lo : x ^ 2 ≤ h) (hi : h ≤ x ^ 2 + 1) :
    ∃ (f : Frame) (n : ℕ), h * f.D = n + f.t ∧ 1 ≤ f.t * x ∧ f.t * x ≤ 4 ∧
      f.β = -Real.arctan f.t ∧ f.γ = Real.arccos (1 - f.t) := by
  obtain ⟨f,n,e,lo,rest⟩ := exists_frame_strong hx lo hi
  exact ⟨f,n,e,by linarith,rest⟩

/-- The core side is integral, so the leftover height can be prescribed
to within one unit even when the container side is real. -/
theorem core_exists {L x : ℝ} (wide : x ^ 2 ≤ L) :
    ∃ (k : ℕ) (h : ℝ), L = k + h ∧ x ^ 2 ≤ h ∧ h ≤ x ^ 2 + 1 := by
  refine ⟨⌊L - x ^ 2⌋₊, L - ⌊L - x ^ 2⌋₊, by ring, ?_, ?_⟩
  · linarith [Nat.floor_le (sub_nonneg.mpr wide)]
  · linarith [Nat.lt_floor_add_one (L - x ^ 2)]

end SquarePacking.WastedSpace.Staircase
