module

public import SquarePacking.CubePacking.CubicWaste.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! # Reducing both ends to smaller one-roof regions

At scale r the minimum side is r². The long sides X and Z can be
arbitrarily large. The constant is deliberately generous. -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

def AtScale (C r : ℝ) : Prop :=
  ∀ (X Z : ℕ) (b s : ℝ), r ^ 2 ≤ X → r ^ 2 ≤ Z → r ^ 2 ≤ b → r ^ 2 ≤ b + s * X → |s| * r ≤ 4 →
    Fill (Roof X b s Z) (Z * area X b s - X * Z * (C / r))

private theorem join_end {X D u s v t d l A B F : ℝ}
    (he : D = l + d) (hl : 0 ≤ l) (hu : 0 ≤ u) (hu' : 0 ≤ u + s * X) (hd : 0 ≤ d)
    (hz : l ≤ D + v) (hz' : l ≤ D + v + t * (D + u)) (hz'' : l ≤ D + v + t * (D + u + s * X))
    (hA : Fill (Roof l (D + v) t X) A) (hB : Fill (Roof X (d + u) s l) B)
    (hF : Fill (EndBox X (d + u) s (d + (v + t * l)) t) F) :
    Fill (EndBox X (D + u) s (D + v) t) (A + (B + F)) := by
  let top : Region := fun x y z => 0 ≤ x ∧ x ≤ X ∧ l ≤ y ∧ y ≤ D + u + s * x ∧
    0 ≤ z ∧ z ≤ D + v + t * y
  have htop : Fill top (B + F) := by
    let low : Region := fun x y z => top x y z ∧ z ≤ l
    let high : Region := fun x y z => top x y z ∧ l ≤ z
    have hb : Fill low B := by
      apply hB.shift 0 l 0
      rintro x y z ⟨hx, hx', hy, hy', hz0, hz1⟩
      have h : l ≤ D + v + t * (y + l) := by
        rcases le_total 0 t with ht | ht
        · linarith only [hz, mul_nonneg ht (show 0 ≤ y + l by linarith)]
        have hmax : y + l ≤ max (D + u) (D + u + s * X) := by
          rcases le_total 0 s with hs | hs
          · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_left hx' hs])
          · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonpos_of_nonneg hs hx])
        rcases le_max_iff.mp hmax with hm | hm
        · linarith only [hz', mul_le_mul_of_nonpos_left hm ht]
        · linarith only [hz'', mul_le_mul_of_nonpos_left hm ht]
      simp only [low, top, add_zero]
      exact ⟨⟨hx, hx', by linarith, by linarith, hz0, hz1.trans h⟩, hz1⟩
    have hf : Fill high F := by
      apply hF.shift 0 l l
      rintro x y z ⟨hx, hx', hy, hy', hz0, hz1⟩
      simp only [high, top, add_zero]
      exact ⟨⟨hx, hx', by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    exact hb.join hf cutZ l (fun _ _ _ h => h) (fun _ _ _ h => h)
  have hbot : Fill (fun x y z => 0 ≤ x ∧ x ≤ X ∧ 0 ≤ y ∧ y ≤ l ∧ 0 ≤ z ∧ z ≤ D + v + t * y)
      A := by
    apply hA.cycle
    rintro x y z ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h5, h6, h1, h2, h3, h4⟩
  apply hbot.join htop cutY l
  · rintro x y z ⟨hx, hx', hy, hy', h1, h2⟩
    have h : 0 ≤ u + s * x := by
      rcases le_total 0 s with hs | hs
      · linarith [mul_nonneg hs hx]
      · linarith [mul_le_mul_of_nonpos_left hx' hs]
    exact ⟨⟨hx, hx', hy, by linarith, h1, h2⟩, hy'⟩
  · rintro x y z ⟨hx, hx', hy, hy', h1, h2⟩
    exact ⟨⟨hx, hx', hl.trans hy, hy', h1, h2⟩, hy⟩

/-- Scale parameter for the induction. -/
def rad (n : ℕ) : ℝ := 2 ^ n

theorem rad_one (n : ℕ) : 1 ≤ rad n := one_le_pow₀ (by norm_num)

theorem rad_pos (n : ℕ) : 0 < rad n := zero_lt_one.trans_le (rad_one _)

theorem rad_add (n i : ℕ) : rad (n + i) = rad n * 2 ^ i := pow_add _ _ _

theorem rad_nat (n : ℕ) : (((2 ^ n) ^ 2 : ℕ) : ℝ) = (rad n) ^ 2 := by simp [rad]

private theorem cut_ends {C R B u s v t : ℝ} {X l : ℕ} (hC : 1 ≤ C) (hp : 0 < R) (hR : 1 ≤ R)
    (he : (l : ℝ) = 12 * R ^ 2) (hX : (4 * R) ^ 2 ≤ X)
    (hs : |s| * (4 * R) ≤ 4) (ht : 0 ≤ t) (htt : t * (4 * R) ≤ 4)
    (hu : 0 ≤ u) (hu' : 0 ≤ u + s * X) (huB : u ≤ B) (huB' : u + s * X ≤ B)
    (hv : 0 ≤ v) (hvB : v + t * ((4 * R) ^ 2 + 1) ≤ B) (hB : 16 * B < (4 * R) ^ 2)
    (ih : AtScale C R)
    (recEnd : Ends X ((2 * R) ^ 2) u s (v + t * l) t
      (2 * (2 * R) ^ 2 * area X ((2 * R) ^ 2 + u) s - 32 * C * X * (2 * R) - 192 * X * B)) :
    Ends X ((4 * R) ^ 2) u s v t
      (2 * (4 * R) ^ 2 * area X ((4 * R) ^ 2 + u) s - 32 * C * X * (4 * R) - 192 * X * B) := by
  let D := (4 * R) ^ 2
  let d := (2 * R) ^ 2
  have de : D = l + d := by unfold D d; linarith
  have ds : d = 4 * R ^ 2 := by unfold d; ring
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : 0 ≤ (l : ℝ) := by positivity
  have h0 : 0 ≤ (X : ℝ) := by positivity
  have hlR : R ^ 2 ≤ l := by linarith [sq_nonneg R]
  have hxR : R ^ 2 ≤ X := by nlinarith
  have hDR : R ^ 2 ≤ D := by linarith
  have hdR : R ^ 2 ≤ d := by linarith [sq_nonneg R]
  have hv' : v + t * (D + 1) ≤ B := hvB
  have hBd : B ≤ d := by unfold d; nlinarith
  have hv1 : v + t ≤ B := by linarith only [hv', mul_nonneg ht (show 0 ≤ D by linarith)]
  have hv2 : v + t * (l + 1) ≤ B := by
    rw [de] at hv'
    linarith only [hv', mul_nonneg ht hd]
  have hl₁ : (l : ℝ) ≤ D - v - t := by linarith
  have ht1 : t ≤ 1 := by nlinarith only [ht, htt, hR]
  have hu1 : t * u ≤ B := (mul_le_of_le_one_left hu ht1).trans huB
  have hu2 : t * (u + s * X) ≤ B := (mul_le_of_le_one_left hu' ht1).trans huB'
  have hl₂ : (l : ℝ) ≤ D - v - t+ -t * (D + u) := by
    unfold D
    linarith only [hu1, hB, hvB, he, hp, sq_nonneg R]
  have hl₃ : (l : ℝ) ≤ D - v - t+ -t * (D + u + s * X) := by
    unfold D
    linarith only [hu2, hB, hvB, he, hp, sq_nonneg R]
  have ha := ih l X (D + v) t hlR hxR (by linarith) (by linarith [mul_nonneg ht hl])
    (by rw [abs_of_nonneg ht]; linarith)
  have hc := ih l X (D - v - t) (-t) hlR hxR (by linarith) (by linarith)
    (by rw [abs_neg, abs_of_nonneg ht]; linarith)
  have hb := ih X l (d + u) s hxR hlR (by linarith) (by linarith) (by linarith)
  obtain ⟨e, f, he₁, hf₁, hr⟩ := recEnd
  have hleft := join_end de hl hu hu' hd (by linarith)
    (by linarith [mul_nonneg ht (show 0 ≤ D + u by linarith)])
    (by linarith [mul_nonneg ht (show 0 ≤ D + u + s * X by linarith)]) ha hb he₁
  rw [show (2 * R) ^ 2 - (v + t * l) - t = d + (-v - t+ -t * l) by unfold d; ring] at hf₁
  rw [show D - v - t = D + (-v - t) by ring] at hc
  have hright := join_end (v := -v - t) (t := -t) de hl hu hu' hd
    (by linarith) (by linarith) (by linarith) hc hb hf₁
  rw [show D + (-v - t) = D - v - t by ring] at hright
  refine ⟨_, _, hleft, hright, ?_⟩
  have hcost : (l : ℝ) * (C / R) = 12 * C * R := by rw [he]; field_simp
  have ht' : (l : ℝ) * t ≤ 12 * C * R := by
    nlinarith only [mul_le_mul_of_nonneg_right htt hp.le, mul_le_mul_of_nonneg_right hC hp.le,
      congrArg (· * t) he]
  change 2 * D * area X (D + u) s - 32 * C * X * (4 * R) - 192 * X * B ≤ _
  change 2 * d * area X (d + u) s - 32 * C * X * (2 * R) - 192 * X * B ≤ _ at hr
  have hrel : 2 * D * area X (D + u) s = 2 * d * area X (d + u) s +
      2 * X * l * D + 2 * l * area X (d + u) s := by rw [de]; unfold area; ring
  unfold area at *
  linarith only [hr, hrel, congrArg (fun z => (X : ℝ) * z) hcost,
    mul_le_mul_of_nonneg_left ht' h0, mul_nonneg (mul_nonneg (by linarith : 0 ≤ C) h0) hp.le]

/-- Each cut divides the short-side parameter by two. The two newly exposed
pieces at each end have a single sloping roof. -/
theorem ends {C B u s v t : ℝ} {X : ℕ} (j : ℕ)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hBD : B ≤ (rad j) ^ 2) (hX : (rad j) ^ 2 ≤ X)
    (hs : |s| * rad j ≤ 4) (hs1 : |s| ≤ 1) (ht : 0 ≤ t) (htt : t * rad j ≤ 4) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hu' : 0 ≤ u + s * X) (huB : u ≤ B) (huB' : u + s * X ≤ B)
    (hv : 0 ≤ v) (hvB : v + t * ((rad j) ^ 2 + 1) ≤ B)
    (ih : ∀ i < j, AtScale C (rad i)) :
    Ends X ((rad j) ^ 2) u s v t
      (2 * (rad j) ^ 2 * area X ((rad j) ^ 2 + u) s - 32 * C * X * rad j - 192 * X * B) := by
  induction j using Nat.strong_induction_on generalizing v with
  | ind j rec =>
    rcases le_or_gt ((rad j) ^ 2) (16 * B) with hstop | hstep
    · obtain ⟨a, b, ha, hb, hab⟩ := grid_ends X (v := v) (sq_nonneg (rad j))
        (huB.trans hBD) (huB'.trans hBD) hs1 ht ht1
      refine ⟨a, b, ha, hb, le_trans ?_ hab⟩
      have hn : 0 ≤ 32 * C * X * rad j :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _))
          (rad_pos _).le
      linarith only [hn, mul_le_mul_of_nonneg_left hstop (Nat.cast_nonneg (α := ℝ) X)]
    have hj : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> norm_num [rad] at hstep <;> linarith
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    let l : ℕ := 12 * (2 ^ i) ^ 2
    have he : (l : ℝ) = 12 * (rad i) ^ 2 := by simp [l, rad]
    have hd : rad (i + 2) = 4 * rad i := by rw [rad_add]; ring
    have hd' : rad (i + 1) = 2 * rad i := by rw [rad_add]; ring
    rw [hd] at hBD hX hs htt hvB hstep ⊢
    have hsmall : B ≤ (rad (i + 1)) ^ 2 := by rw [hd']; nlinarith only [hstep, sq_nonneg (rad i)]
    have hsm : (rad (i + 1)) ^ 2 ≤ X := by
      rw [hd']; nlinarith only [hX, sq_nonneg (rad i)]
    have hbound : v + t * l + t * ((rad (i + 1)) ^ 2 + 1) ≤ B := by
      rw [hd', he]
      linarith only [hvB]
    have H := rec (i + 1) (by omega) hsmall hsm (by rw [hd']; linarith only [hs])
      (by rw [hd']; linarith only [htt]) (v := v + t * l)
      (add_nonneg hv (mul_nonneg ht (Nat.cast_nonneg _))) hbound
      (fun m hm => ih m (by omega))
    rw [hd'] at H
    exact cut_ends hC (rad_pos i) (rad_one i) he hX hs ht htt hu hu' huB huB' hv hvB hstep
      (ih i (by omega)) H

end SquarePacking.HypercubePacking.CubicWaste
