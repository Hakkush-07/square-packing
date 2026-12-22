module

public import SquarePacking.WastedSpace.Staircase.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One auxiliary angle for rectangles of many widths -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.NonintegerOptima

open Staircase Set

private theorem auxiliary {q : ℝ} (hq : 2000000 ≤ q) :
    ∃ f : Frame, (1 - f.C) * q ^ 2 = 1 ∧ f.t * q ≤ 2 := by
  have qp : 0 < q := by linarith
  let c := 1 - 1 / q ^ 2
  have eq : (1 - c) * q ^ 2 = 1 := by unfold c; field_simp; ring
  have lo : 9 / 10 ≤ c := by
    unfold c
    linarith [(div_le_iff₀ (sq_pos_of_pos qp)).mpr (by nlinarith : (1 : ℝ) ≤ 1 / 10 * q ^ 2)]
  have cp : 0 < c := by linarith
  have hi : c < 1 := sub_lt_self _ (by positivity)
  let p := Real.sqrt (1 - c ^ 2)
  have pp : 0 < p := Real.sqrt_pos.mpr (by nlinarith)
  have ps : p ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have pq : p / c * q ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ cp]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, ps, show 1 - c ^ 2 = (1 + c) * (1 - c) by ring, mul_assoc, eq]
    nlinarith
  have sm : p / c ≤ 1 / 1000000 := by
    apply le_of_mul_le_mul_right _ qp
    linarith
  let f := Frame.ofSlope (p / c) (div_pos pp cp) sm
  have same : f.C = c := by
    have h : (1 + f.t ^ 2) * c ^ 2 = 1 := by
      change (1 + (p / c) ^ 2) * c ^ 2 = 1
      field_simp
      linarith
    exact (sq_eq_sq₀ f.Cp.le cp.le).mp (mul_left_cancel₀
      (by positivity : 0 < 1 + f.t ^ 2).ne' (f.Csq.trans h.symm))
  exact ⟨f, by rw [same]; exact eq, pq⟩

private theorem fit_band (f : Frame) {A : Set ℝ} (zero : 0 ∈ A) (ang : f.β ∈ A)
    {d h : ℝ} {n : ℕ} (height : h * f.D = n + f.t) (hh : 0 ≤ h) (wide : f.t * h ≤ d) :
    Fits A (box d h) (d * h - d * f.t - 2 * (1 + 3 * h)) := by
  apply f.band ang height (w₀ := 0) le_rfl hh (by linarith)
  intro W hw
  obtain ⟨a, ha⟩ := exists_nat_ge h
  exact (f.grid_aux zero a hw.1 hh ha).lower (by linarith [hw.2])

/-- The top band absorbs the fractional width to within one part in q².
Turning the band preserves its signed angle modulo a quarter turn. -/
theorem rectangles {q : ℕ} (hq : 2000000 ≤ (q : ℝ)) :
    ∃ γ : ℝ, ∀ {A : Set ℝ}, 0 ∈ A → γ ∈ A → ∀ B : ℝ, 4 * (q : ℝ) ^ 2 ≤ B →
      Fits A (box B ((q : ℝ) ^ 3)) (B * (q : ℝ) ^ 3 - 27 * (q : ℝ) ^ 2) := by
  obtain ⟨f, eq, tq⟩ := auxiliary hq
  refine ⟨f.β, ?_⟩
  intro A zero ang B big
  let x : ℝ := q
  change 2000000 ≤ x at hq
  change (1 - f.C) * x ^ 2 = 1 at eq
  change f.t * x ≤ 2 at tq
  change 4 * x ^ 2 ≤ B at big
  have xp : 0 < x := by linarith
  have xl : x ≤ x ^ 2 := by nlinarith
  have p := mul_pos f.ht f.Cp
  have pu : f.t * f.C ≤ 1 / 2 := by
    linarith [f.small, mul_le_of_le_one_right f.ht.le f.Cle]
  let u := 2 + f.t * f.C - (B - ⌊B⌋₊)
  have bf := Nat.floor_le (by linarith : 0 ≤ B)
  have up : 0 ≤ u := by unfold u; linarith [Nat.lt_floor_add_one B]
  have uu : u ≤ 5 / 2 := by unfold u; linarith
  let n := ⌈u * x ^ 2⌉₊
  have nl : u * x ^ 2 ≤ n := Nat.le_ceil _
  have nu : (n : ℝ) < u * x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have n3 : (n : ℝ) ≤ 3 * x ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right uu (sq_nonneg x)]
  have sub : n ≤ ⌊B⌋₊ + 2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith [Nat.lt_floor_add_one B]
  let g := ⌊B⌋₊ + 2 - n
  have ge : (g : ℝ) = ⌊B⌋₊ + 2 - (n : ℝ) := by unfold g; rw [Nat.cast_sub sub]; push_cast; rfl
  let h := (n + f.t) * f.C
  have hp : 0 < h := mul_pos (by have := f.ht; positivity) f.Cp
  have height : h * f.D = n + f.t := by unfold h; rw [mul_assoc, f.CD, mul_one]
  have hu : h ≤ 4 * x ^ 2 := by
    unfold h
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) f.Cle]
  have gap : (B - g - h) * x ^ 2 = n - u * x ^ 2 := by
    rw [ge]
    unfold h u
    linarith only [congrArg (fun z : ℝ => n * z) eq]
  have room : g + h ≤ B := by
    have := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (B - g - h) * x ^ 2) (sq_pos_of_pos xp)
    linarith
  have wide : f.t * h ≤ x ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left hu f.ht.le, mul_le_mul_of_nonneg_right tq xp.le,
      mul_le_mul_of_nonneg_right (show 8 ≤ x ^ 2 by linarith) xp.le]
  let bot := {z : Point | z ∈ box B (x ^ 3) ∧ z.1 < g}
  let top := {z : Point | z ∈ box B (x ^ 3) ∧ g < z.1}
  have grid : Fits A bot (g * (x ^ 3)) := by
    apply (Fits.grid zero g (q ^ 3)).mono
    · rintro z ⟨a, b, c, d⟩
      exact ⟨⟨a, by linarith, c, by simpa [x] using d⟩, b⟩
    · simp [x]
  have strip := fit_band f zero ang height hp.le wide
  have turn : Fits A top (x ^ 3 * h - x ^ 3 * f.t - 2 * (1 + 3 * h)) := by
    apply strip.turn (g + h) 0
    rintro z ⟨a, b, c, d⟩
    exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) g], by linarith, by simpa, by simpa⟩,
      by linarith⟩
  apply (grid.add turn (T := box B (x ^ 3)) (fun _ z => z.1) (fun _ z => z.1)
    (fun _ a b => (not_lt.mpr a.2.le) b.2)).lower
  change B * x ^ 3 - 27 * x ^ 2 ≤ _
  have tiny : (B - g - h) * x ^ 2 ≤ 1 := by linarith only [gap, nu]
  linarith only [hu, mul_le_mul_of_nonneg_right tq (sq_nonneg x),
    mul_le_mul_of_nonneg_right tiny xp.le, show x + 2 ≤ x ^ 2 by nlinarith]

end SquarePacking.WastedSpace.NonintegerOptima
