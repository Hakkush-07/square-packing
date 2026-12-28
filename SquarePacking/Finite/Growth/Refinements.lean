module

public import SquarePacking.Finite.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From additional Fourier estimates to a deletion bound

Each row consists of a waste threshold and a new denominator. The threshold
test uses the previous denominator, so it can be run without knowing the
actual waste of a packing. The four large-scale estimates are explicit inputs.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.Growth

def scales : List (ℕ × ℝ) := [(1000, 6.5), (8000, 4.5), (10^6, 3), (10^9, 2)]

def select (k : ℕ) (d : ℝ) : List (ℕ × ℝ) → ℝ
  | [] => d
  | (w, next) :: rest =>
    if d ^ 3 * (w : ℝ) ^ 8 ≤ (k : ℝ) ^ 3 then select k next rest else d

/-- Extra rows of the paper, cubed to avoid fractional powers. -/
def Additional (k m : ℕ) : Prop :=
  ∀ L : ℝ, Packing (Fin (k ^ 2 + m)) L L → 0 ≤ L → L < k + 1 →
    let E := L ^ 2 - ((k : ℝ) ^ 2 + m)
    ∀ row ∈ scales, (row.1 : ℝ) ≤ E → (k : ℝ) ^ 3 < row.2 ^ 3 * E ^ 8

theorem select_bound {k : ℕ} {d E : ℝ} (he : 0 ≤ E) (hd : 0 < d)
    (base : (k : ℝ) ^ 3 < d ^ 3 * E ^ 8) (rows : List (ℕ × ℝ))
    (tests : ∀ row ∈ rows, 0 < row.2 ∧
      ((row.1 : ℝ) ≤ E → (k : ℝ) ^ 3 < row.2 ^ 3 * E ^ 8)) :
    0 < select k d rows ∧ (k : ℝ) ^ 3 < select k d rows ^ 3 * E ^ 8 := by
  induction rows generalizing d with
  | nil => exact ⟨hd, base⟩
  | cons row rest ih =>
    obtain ⟨w, next⟩ := row
    rw [select]
    split
    next pass =>
      have over : (w : ℝ) ≤ E := by
        by_contra! below
        exact base.not_ge ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ he below.le 8) (pow_pos hd 3).le).trans pass)
      obtain ⟨pos, bound⟩ := tests (w, next) List.mem_cons_self
      exact ih pos (bound over) (fun r hr => tests r (List.mem_cons_of_mem _ hr))
    next => exact ⟨hd, base⟩

private theorem power_iff {k : ℕ} {d E : ℝ} (he : 0 ≤ E) (hd : 0 < d) :
    ((k : ℝ) / d) ^ (3 / 8 : ℝ) < E ↔ (k : ℝ) ^ 3 < d ^ 3 * E ^ 8 := by
  rw [← pow_lt_pow_iff_left₀ (by positivity) he (by decide : 8 ≠ 0),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [div_pow, div_lt_iff₀ (by positivity), mul_comm (E ^ 8)]

theorem refined {k m : ℕ} (hk : 610 ≤ k) (hm : 1 ≤ m) (geom : Reduction k m)
    (checks : Checks) (extra : Additional k m)
    {L : ℝ} (p : Packing (Fin (k ^ 2 + m)) L L) (hl : 0 ≤ L) (hu : L < k + 1) :
    (k : ℝ) ^ 2 + m + max 5 (((k : ℝ) / select k (denominator k) scales) ^ (3 / 8 : ℝ)) <
      L ^ 2 := by
  let E := L ^ 2 - ((k : ℝ) ^ 2 + m)
  have h : correction k < E := by
    have := strict hk hm geom checks p hl hu
    unfold E
    linarith
  obtain ⟨five, base⟩ := max_lt_iff.mp h
  have pos : 0 ≤ E := by linarith
  have hd : 0 < denominator k := by unfold denominator; split <;> norm_num
  have positive : ∀ row ∈ scales, 0 < row.2 := by norm_num [scales]
  obtain ⟨hp, bound⟩ := select_bound pos hd ((power_iff pos hd).mp base) scales
    (fun r hr => ⟨positive r hr, extra L p hl hu r hr⟩)
  have claim := max_lt five ((power_iff pos hp).mpr bound)
  unfold E at claim
  linarith

/-- By this side the integer tests have reached the last coefficient. -/
theorem last {k : ℕ} (hk : 3 * 10 ^ 24 ≤ k) : select k (denominator k) scales = 2 := by
  have big : (3 * 10 ^ 24 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := by
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) 3
  have first : 14 ^ 3 * 101 ^ 8 ≤ k ^ 3 :=
    le_trans (by decide) (Nat.pow_le_pow_left hk 3)
  norm_num [denominator, first, scales, select]
  split_ifs <;> first | rfl | linarith

theorem deletions {k : ℕ} (hk : 3 * 10 ^ 24 ≤ k)
    (geom : ∀ m : ℕ, 1 ≤ m → Reduction k m) (checks : Checks)
    (extra : ∀ m : ℕ, 1 ≤ m → Additional k m) :
    ⌊((k : ℝ) / 2) ^ (3 / 8 : ℝ)⌋₊ ≤ cStar (k + 1) := by
  let d := ⌊((k : ℝ) / 2) ^ (3 / 8 : ℝ)⌋₊
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have floor : (d : ℝ) ≤ ((k : ℝ) / 2) ^ (3 / 8 : ℝ) := Nat.floor_le (by positivity)
  have le : d ≤ k := by
    have h : ((k : ℝ) / 2) ^ (3 / 8 : ℝ) ≤ k := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0),
        ← Real.rpow_mul_natCast (by positivity)]
      norm_num
      exact (pow_le_pow_left₀ (by positivity) (show (k : ℝ) / 2 ≤ k by linarith) 3).trans
        (pow_le_pow_right₀ hk' (by decide))
    exact_mod_cast floor.trans h
  let m := 2 * k + 1 - d
  have hm : 1 ≤ m := by unfold m; omega
  have count : k ^ 2 + m + d = (k + 1) ^ 2 := by
    rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring]
    unfold m
    omega
  have under : k ^ 2 + m ≤ (k + 1) ^ 2 := by omega
  have fits := (minimumSide_mono under).trans_eq (minimumSide_sq (k + 1))
  have eq : minimumSide (k ^ 2 + m) = (↑(k + 1 : ℕ) : ℝ) := by
    apply le_antisymm fits
    by_contra! small
    rw [Nat.cast_add, Nat.cast_one] at small
    obtain ⟨hl, ⟨p⟩⟩ := minimumSide_attained (k ^ 2 + m)
    have h := refined (by omega) hm (geom m hm) checks (extra m hm) p hl small
    rw [last hk] at h
    have hc : (k : ℝ) ^ 2 + m + d = ((k : ℝ) + 1) ^ 2 := by exact_mod_cast count
    linarith only [hc, h, floor.trans (le_max_right 5 _), pow_le_pow_left₀ hl small.le 2]
  have strict := (minimumSide_eq_integer_iff (by omega) under).mp eq
  have defeq := packingDeficiency_eq_cStar_add_one (show 0 < k + 1 by omega)
  unfold packingDeficiency at defeq
  change d ≤ _
  omega

end SquarePacking.Finite.Growth
