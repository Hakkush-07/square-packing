module

public import SquarePacking.CubePacking.CubicWaste.Subdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reassembling the sloping prism from the two ends and the middle -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

variable {h : ℝ} {m : ℕ}

/-- Glue the two end packings to the same family of tilted strips. -/
private theorem glue (A : Tilt h m) {X Z : ℕ} {u s r : ℝ}
    (hz : (Z : ℝ) = m + 2 * h ^ 2)
    (hu : |s| ≤ u) (hu' : |s| ≤ u + s * X)
    (hv : u ≤ h ^ 2) (hv' : u + s * X ≤ h ^ 2)
    (hE : Ends X (h ^ 2) u s 0 A.t r) :
    Fill (Roof X (h ^ 2 + u) s Z)
      (r + (A.W * area X (h ^ 2 + u) s - A.W * X * (|s| / 2 + 10 / h))) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hE
  have hmid := A.middle X (h ^ 2 + u) s (h ^ 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have ht : A.t ≤ 1 := by nlinarith only [A.small, A.tn, A.scale]
  have hf : A.t * (1 + 2 * h ^ 2) ≤ h ^ 2 := by
    nlinarith only [ht, mul_le_mul_of_nonneg_right A.small A.hp.le, A.scale,
      sq_nonneg (h - 10)]
  have hwall {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ X) (hy : 0 ≤ y) (hy' : y ≤ h ^ 2 + u + s * x) :
      0 ≤ A.t * y ∧ h ^ 2 + A.W + A.t * y ≤ Z := by
    have hl := slope_bound (lo := |s|) hu hu' hv hv' hx hx'
    have ht' := mul_le_mul_of_nonneg_left (show 1 + y ≤ 1 + 2 * h ^ 2 by linarith) A.tn
    unfold Tilt.W
    exact ⟨mul_nonneg A.tn hy, by linarith only [hz, ht', hf]⟩
  let S : Region := fun x y z => Roof X (h ^ 2 + u) s Z x y z ∧ z - A.t * y ≤ h ^ 2 + A.W
  let T : Region := fun x y z => Roof X (h ^ 2 + u) s Z x y z ∧ h ^ 2 + A.W ≤ z - A.t * y
  have hr : Fill T b := by
    apply hb.flipZ Z
    rintro x y z ⟨hx, hx', hy, hy', hz1, hz2⟩
    have hwt := (hwall hx hx' hy hy').1
    have hmn := Nat.cast_nonneg (α := ℝ) m
    simp only [T, Roof, Tilt.W]
    exact ⟨⟨hx, hx', hy, hy', by linarith [A.tn, sq_nonneg h], by linarith⟩, by linarith⟩
  have hl : Fill S (a + (A.W * area X (h ^ 2 + u) s - A.W * X * (|s| / 2 + 10 / h))) := by
    apply ha.join hmid (cutWall A.t) (h ^ 2)
    · rintro x y z ⟨hx, hx', hy, hy', hz1, hz2⟩
      have hh := hwall hx hx' hy hy'
      exact ⟨⟨⟨hx, hx', hy, hy', hz1, by linarith [A.Wn]⟩, by linarith [A.Wn]⟩, by linarith⟩
    · rintro x y z ⟨hx, hx', hy, hy', hz1, hz2⟩
      have hh := hwall hx hx' hy hy'
      exact ⟨⟨⟨hx, hx', hy, hy', by linarith [sq_nonneg h], by linarith⟩, hz2⟩, hz1⟩
  exact (hl.join hr (cutWall A.t) (h ^ 2 + A.W)
    (fun _ _ _ p => p) (fun _ _ _ p => p)).mono (by linarith only [hab])

private theorem expense {C X Z : ℝ} (A : Tilt h m)
    (hC : 1000000 ≤ C) (hX : 0 ≤ X) (hZ : (128 * h) ^ 2 ≤ Z)
    (hz : Z = m + 2 * h ^ 2) {s G : ℝ} (hs : |s| * (128 * h) ≤ 4) (hG : 0 ≤ G) :
    Z * G - X * Z * (C / (128 * h)) ≤
    (2 * h ^ 2 * G - 32 * C * X * h - 192 * X * (16 * (128 * h))) +
      (A.W * G - A.W * X * (|s| / 2 + 10 / h)) := by
  have hp := A.hp
  have hn := (sq_nonneg _).trans hZ
  have hw : A.W ≤ Z := by
    unfold Tilt.W
    nlinarith only [hz, A.scale, A.small, A.tn, mul_le_mul_of_nonneg_left A.scale A.tn]
  have hmass : Z * G ≤ 2 * h ^ 2 * G + A.W * G := by
    unfold Tilt.W
    rw [hz]
    linarith only [mul_nonneg A.tn hG]
  have hm : A.W * X * (|s| / 2 + 10 / h) ≤ Z * X * (12 / h) := by
    have hc : |s| / 2 + 10 / h ≤ 12 / h := by field_simp; linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hw hX) hc (by positivity)
      (mul_nonneg hn hX)
  have hb : 32 * C * X * h + 192 * X * (16 * (128 * h)) + Z * X * (12 / h) ≤
      X * Z * (C / (128 * h)) := by
    have ht : 32 * C * h + 192 * (16 * (128 * h)) + Z * (12 / h) ≤ Z * (C / (128 * h)) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hZ (show 0 ≤ C by linarith),
        mul_le_mul_of_nonneg_right hC hn, hZ, sq_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left ht hX]
  linarith only [hb, hm, hmass]

/-- The middle and end terms together fit the inductive budget. -/
theorem top {C u s : ℝ} {X Z : ℕ} (j : ℕ) (hC : 1000000 ≤ C) (h : ℝ) (hj : rad j = h)
    (hh : 2048 ≤ h) (hX : (128 * h) ^ 2 ≤ X) (hZ : (128 * h) ^ 2 ≤ Z)
    (hs : |s| * (128 * h) ≤ 4) (hu : 1 ≤ u) (hu' : 1 ≤ u + s * X)
    (hv : u ≤ 16 * (128 * h)) (hv' : u + s * X ≤ 16 * (128 * h))
    (ih : ∀ i < j, AtScale C (rad i)) :
    Fill (Roof X (h ^ 2 + u) s Z) (Z * area X (h ^ 2 + u) s - X * Z * (C / (128 * h))) := by
  have hp : 0 < h := by linarith
  have hD : 16 * (128 * h) ≤ h ^ 2 := by nlinarith
  let H := (2 ^ j) ^ 2
  have hH : (H : ℝ) = h ^ 2 := (rad_nat j).trans (by rw [hj])
  have hn : 2 * H ≤ Z := by
    have he : 2 * (H : ℝ) ≤ Z := by nlinarith only [hH, hZ, sq_nonneg h]
    exact_mod_cast he
  let m := Z - 2 * H
  have hz : (Z : ℝ) = m + 2 * h ^ 2 := by
    unfold m; rw [Nat.cast_sub hn, Nat.cast_mul, hH]; norm_num
  obtain ⟨A⟩ := Tilt.exists_tilt (m := m) (show 10 ≤ h by linarith)
    (by nlinarith only [hZ, hz, sq_nonneg h])
  have ht : A.t ≤ 1 := by nlinarith only [A.small, A.tn, A.scale]
  have ha : |s| ≤ 1 := by nlinarith only [hs, hh, abs_nonneg s]
  have hE := ends (s := s) (v := 0) (t := A.t) j (by linarith : 1 ≤ C)
    (by linarith : 1 ≤ 16 * (128 * h)) (by rwa [hj]) (X := X)
    (by rw [hj]; nlinarith only [hX, sq_nonneg h])
    (by rw [hj]; linarith) ha A.tn (by rw [hj]; exact A.small) ht
    (by linarith : 0 ≤ u) (by linarith) hv hv' (le_refl _)
    (by rw [hj]; linarith only [ht, hh, mul_le_mul_of_nonneg_right A.small hp.le]) ih
  rw [hj] at hE
  have hg : 0 ≤ area X (h ^ 2 + u) s :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hu, hu', sq_nonneg h])
  exact (glue A hz (ha.trans hu) (ha.trans hu') (hv.trans hD) (hv'.trans hD) hE).mono
    (expense A hC (Nat.cast_nonneg _) hZ hz hs hg)

end SquarePacking.HypercubePacking.CubicWaste
