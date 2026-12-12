module

public import SquarePacking.CubePacking.CubicWaste.Roof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Removing the integrality restrictions

With one or zero integral sides, cut two sides at integer coordinates.
Only one piece still needs the induction hypothesis at half the scale and
its volume is at most a twelfth of the original. -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

def Good (C n X Y Z : ℝ) : Prop :=
  Fill (Box X Y Z) (X * Y * Z - X * Y * Z * (C / n ^ 3))

variable {X Y Z C n : ℝ}

private theorem Good.swap (h : Good C n X Y Z) : Good C n Y X Z := by
  unfold Good at *
  rw [mul_comm Y X]
  exact h.swapXY fun _ _ _ p => ⟨p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2⟩

private theorem Good.cycle (h : Good C n X Y Z) : Good C n Z X Y := by
  unfold Good at *
  rw [show Z * X * Y = X * Y * Z by ring]
  exact h.cycle fun _ _ _ p => ⟨p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩

private theorem aligned (j : ℕ) (X Z : ℕ)
    (hx : (rad j) ^ 2 ≤ X) (hy : (rad j) ^ 2 ≤ Y) (hz : (rad j) ^ 2 ≤ Z) :
    Good 1000000 (rad j) X Y Z := by
  have hn := rad_pos j
  have h := one_roof j (C := 1000000) le_rfl X Z Y 0 hx hz hy (by simpa) (by simp)
  unfold Roof at h
  simp only [zero_mul, add_zero, area, zero_div] at h
  unfold Good Box
  apply h.mono
  rw [show (Z : ℝ) * (X * Y) = X * Y * Z by ring]
  apply sub_le_sub le_rfl
  have hle := mul_le_mul_of_nonneg_right hy (show 0 ≤ (X : ℝ) * Z by positivity)
  field_simp
  linarith only [hle]

private theorem boxX {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : Fill (Box a Y Z) u) (hr : Fill (Box b Y Z) v) : Fill (Box (a + b) Y Z) (u + v) := by
  have h : Fill (fun x y z => Box (a + b) Y Z x y z ∧ a ≤ x) v := by
    apply hr.shift a 0 0
    rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    simp only [Box, add_zero]
    exact ⟨⟨by linarith, by linarith, hy, hy', hz, hz'⟩, by linarith⟩
  apply hl.join h cutX a
  · rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    exact ⟨⟨hx, by linarith, hy, hy', hz, hz'⟩, hx'⟩
  · exact fun _ _ _ h => h

private theorem boxY {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : Fill (Box X a Z) u) (hr : Fill (Box X b Z) v) : Fill (Box X (a + b) Z) (u + v) := by
  have h : Fill (fun x y z => Box X (a + b) Z x y z ∧ a ≤ y) v := by
    apply hr.shift 0 a 0
    rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    simp only [Box, add_zero]
    exact ⟨⟨hx, hx', by linarith, by linarith, hz, hz'⟩, by linarith⟩
  apply hl.join h cutY a
  · rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    exact ⟨⟨hx, hx', hy, by linarith, hz, hz'⟩, hy'⟩
  · exact fun _ _ _ h => h

private theorem trim (hn : 4 ≤ n) (hx : (2 * n) ^ 2 ≤ X) :
    ∃ a : ℕ, ∃ r : ℝ, X = a + r ∧ n ^ 2 ≤ a ∧ n ^ 2 ≤ r ∧ 32 * r ≤ 9 * X := by
  let a := ⌊X - n ^ 2⌋₊
  have h : (a : ℝ) ≤ X - n ^ 2 := Nat.floor_le (by nlinarith)
  have h' : X - n ^ 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨a, X - a, by ring, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cost {a b r t : ℝ} (hn : 0 < n) (hc : 0 ≤ C)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) (hz : 0 ≤ Z)
    (hr' : 32 * r ≤ 9 * (a + r)) (ht' : 32 * t ≤ 9 * (b + t))
    (h1 : Good C n a (b + t) Z) (h2 : Good C n r b Z)
    (h3 : Good (32 * C) n r t Z) : Good (32 * C) (2 * n) (a + r) (b + t) Z := by
  unfold Good at *
  apply (boxX ha hr h1 (boxY hb ht h2 h3)).mono
  have hw : 12 * r * t ≤ (a + r) * (b + t) := by
    have hu := mul_le_mul hr' ht' (by positivity) (by linarith)
    linarith only [hu, mul_nonneg hr ht]
  have hc' := mul_le_mul_of_nonneg_right hw (mul_nonneg hz hc)
  have hp := mul_nonneg (mul_nonneg hr ht) (mul_nonneg hz hc)
  field_simp
  linarith only [hc', hp]

private theorem lift (hC : 1000000 ≤ C)
    (base : ∀ j X Y, (rad j) ^ 2 ≤ X → (rad j) ^ 2 ≤ Y → (rad j) ^ 2 ≤ Z →
      ((∃ a : ℕ, X = a) ∨ (∃ a : ℕ, Y = a)) → Good C (rad j) X Y Z)
    (j : ℕ) (X Y : ℝ) (hx : (rad j) ^ 2 ≤ X) (hy : (rad j) ^ 2 ≤ Y) (hz : (rad j) ^ 2 ≤ Z) :
    Good (32 * C) (rad j) X Y Z := by
  induction j generalizing X Y with
  | zero =>
    have h : rad 0 = 1 := by norm_num [rad]
    rw [h] at *
    unfold Good
    apply Fill.empty
    have hp : 0 ≤ X * Y * Z :=
      mul_nonneg (mul_nonneg ((sq_nonneg _).trans hx) ((sq_nonneg _).trans hy))
        ((sq_nonneg _).trans hz)
    exact sub_nonpos.mpr (le_mul_of_one_le_right hp (by norm_num; linarith))
  | succ j ih =>
    have he : rad (j + 1) = 2 * rad j := by rw [rad_add]; ring
    rw [he] at hx hy hz ⊢
    have hp := rad_pos j
    have hx0 := (sq_nonneg _).trans hx
    have hy0 := (sq_nonneg _).trans hy
    have hz0 := (sq_nonneg _).trans hz
    rcases le_or_gt 4 (rad j) with hn | hn
    · obtain ⟨a, r, rfl, ha, hr, hr'⟩ := trim hn hx
      obtain ⟨b, t, rfl, hb, ht, ht'⟩ := trim hn hy
      have hz' : (rad j) ^ 2 ≤ Z := by nlinarith
      exact cost hp (by linarith : 0 ≤ C) (Nat.cast_nonneg _) ((sq_nonneg _).trans hr)
        (Nat.cast_nonneg _) ((sq_nonneg _).trans ht) hz0 hr' ht'
        (base _ _ _ ha (by nlinarith) hz' (.inl ⟨a, rfl⟩))
        (base _ _ _ hr hb hz' (.inr ⟨b, rfl⟩)) (ih r t hr ht hz')
    · apply Fill.empty
      have hvol := mul_nonneg (mul_nonneg hx0 hy0) hz0
      apply sub_nonpos.mpr
      apply le_mul_of_one_le_right hvol
      apply (le_div_iff₀ (by positivity : 0 < (2 * rad j) ^ 3)).mpr
      linarith only [hC, pow_le_pow_left₀ hp.le hn.le 3]

private theorem two_real (Z j : ℕ) (X Y : ℝ)
    (hx : (rad j) ^ 2 ≤ X) (hy : (rad j) ^ 2 ≤ Y) (hz : (rad j) ^ 2 ≤ Z) :
    Good (32 * 1000000) (rad j) X Y Z := by
  refine lift le_rfl ?_ j X Y hx hy hz
  rintro k a b ha hb hc (⟨w, rfl⟩ | ⟨w, rfl⟩)
  · exact aligned k w Z ha hb hc
  · exact (aligned k w Z hb ha hc).swap

theorem arbitrary_box (j : ℕ) (X Y Z : ℝ)
    (hx : (rad j) ^ 2 ≤ X) (hy : (rad j) ^ 2 ≤ Y) (hz : (rad j) ^ 2 ≤ Z) :
    Good (32 * (32 * 1000000)) (rad j) X Y Z := by
  refine lift (by norm_num) ?_ j X Y hx hy hz
  rintro k a b ha hb hc (⟨w, rfl⟩ | ⟨w, rfl⟩)
  · exact (two_real w k b Z hb hc ha).cycle
  · exact (two_real w k a Z ha hc hb).cycle.swap

end SquarePacking.HypercubePacking.CubicWaste
