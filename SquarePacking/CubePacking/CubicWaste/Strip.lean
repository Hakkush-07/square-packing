module

public import SquarePacking.CubePacking.CubicWaste.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing a strip whose height varies with the slice -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

def Band (g a t w : ℝ) : Region := fun x y z =>
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ g ∧ a ≤ z - t * y ∧ z - t * y ≤ a + w

theorem unit_slices {S : Region} {φ : ℝ → ℝ → ℝ → ℝ} (c : Cut φ)
    (n : ℕ) (r : ℝ)
    (h : ∀ i < n, Fill (fun x y z => S x y z ∧ (i : ℝ) ≤ φ x y z ∧ φ x y z ≤ i + 1) r) :
    Fill S (n * r) := by
  simpa using slices (S := S) c (fun i => (i : ℝ)) (fun _ _ hij => Nat.cast_le.mpr hij)
    n (fun _ => r) (by simpa using h)

namespace Tilt

variable {h : ℝ} {m : ℕ} (A : Tilt h m)

private theorem horizontal (a : ℝ) (J : ℕ) :
    Fill (Band J a A.t A.W) ((J : ℝ) * m) := by
  apply unit_slices cutY
  intro i hi
  have hg : Fill (Box 1 1 m) (m : ℝ) := by simpa using grid 1 1 m
  apply hg.shift 0 i (a + A.t * (i + 1))
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  have hi' : (i : ℝ) + 1 ≤ J := by exact_mod_cast hi
  have hn : 0 ≤ (i : ℝ) := by positivity
  simp only [Band, W, add_zero]
  refine ⟨⟨hx, hx', by linarith, by linarith, ?_, ?_⟩, by linarith, by linarith⟩
  · linarith only [hz, mul_le_mul_of_nonneg_left hy' A.tn]
  · linarith only [hz', mul_nonneg A.tn hy]

private theorem tilted (a : ℝ) (K : ℕ) :
    Fill (Band (A.s + K * A.c) a A.t A.W) ((K : ℝ) * A.k) := by
  let w (j : ℕ) := a + (j : ℝ) / A.c
  have hw : Monotone w := fun i j hij => add_le_add le_rfl
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) A.cp.le)
  have hs : (∑ _i ∈ range A.k, (K : ℝ)) = (K : ℝ) * A.k := by simp [mul_comm]
  rw [← hs]
  apply slices (cutWall A.t) w hw
  intro j hj
  have hg : Fill (Box 1 K 1) (K : ℝ) := by simpa using grid 1 K 1
  apply hg.tilt A.unit A.s (w j + A.t * A.s)
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  have he : A.s * y + A.c * z + (w j + A.t * A.s) - A.t * (A.c * y - A.s * z + A.s) =
      w j + z * (1 / A.c) := by
    rw [← A.trig]
    have hu := congrArg (fun v => v * y) A.tangent
    linarith only [hu]
  have hu : w (j + 1) = w j + 1 / A.c := by simp [w, add_div, add_assoc]
  have hlo : a ≤ w j := by simpa [w] using hw (Nat.zero_le j)
  have hhi : w (j + 1) ≤ a + A.W := by
    have hright : w A.k = a + A.W := by
      change a + (A.k : ℝ) / A.c = a + (m + A.t)
      rw [← A.count, mul_div_cancel_left₀ _ A.cp.ne']
    exact (hw hj).trans_eq hright
  have hzlo : w j ≤ w j + z * (1 / A.c) :=
    le_add_of_nonneg_right (mul_nonneg hz (one_div_nonneg.mpr A.cp.le))
  have hzhi : w j + z * (1 / A.c) ≤ w (j + 1) := by
    rw [hu]
    exact add_le_add le_rfl (mul_le_of_le_one_left (one_div_nonneg.mpr A.cp.le) hz')
  simp only [Band, he]
  refine ⟨⟨hx, hx', ?_, ?_, hlo.trans hzlo, hzhi.trans hhi⟩, hzlo, hzhi⟩
  · linarith only [mul_nonneg A.cp.le hy, mul_le_mul_of_nonneg_left hz' A.sn]
  · linarith only [mul_le_mul_of_nonneg_left hy' A.cp.le, mul_nonneg A.sn hz]

/-- The two walls are fixed for all admissible heights. -/
theorem band {g : ℝ} (hg : h ^ 2 ≤ g) (hg' : g ≤ 2 * h ^ 2) (a : ℝ) :
    Fill (Band g a A.t A.W) (A.W * (g - 10 / h)) := by
  obtain ⟨J, K, hjk, hcost⟩ := A.rows hg hg'
  have ht : Fill (fun x y z => 0 ≤ x ∧ x ≤ 1 ∧ (J : ℝ) ≤ y ∧ y ≤ g ∧
      a ≤ z - A.t * y ∧ z - A.t * y ≤ a + A.W) ((K : ℝ) * A.k) := by
    apply (A.tilted (a + A.t * J) K).shift 0 J 0
    rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    simp only [add_zero]
    exact ⟨hx, hx', by linarith, by linarith, by linarith, by linarith⟩
  have hj : (J : ℝ) ≤ g := by
    linarith only [hjk, A.sn, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) A.cp.le]
  refine Fill.mono ((A.horizontal a J).join ht cutY J ?_ ?_) (by rwa [mul_sub])
  · rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    exact ⟨⟨hx, hx', hy, hy'.trans hj, hz, hz'⟩, hy'⟩
  · rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    exact ⟨⟨hx, hx', (Nat.cast_nonneg _).trans hy, hy', hz, hz'⟩, hy⟩

end Tilt

/-- The area under the affine roof of intercept b and slope s. -/
def area (X b s : ℝ) := X * (b + s * X / 2)

theorem sum_mid (X : ℕ) (a b : ℝ) :
    (∑ i ∈ range X, (a + b * ((i : ℝ) + 1 / 2))) = area X a b := by
  induction X with
  | zero => simp [area]
  | succ X ih => rw [sum_range_succ, ih]; unfold area; push_cast; ring

theorem slope_bound {b s lo hi X x : ℝ}
    (ha : lo ≤ b) (hb : lo ≤ b + s * X) (hc : b ≤ hi) (hd : b + s * X ≤ hi)
    (hx : 0 ≤ x) (hx' : x ≤ X) : lo ≤ b + s * x ∧ b + s * x ≤ hi := by
  rcases le_total 0 s with h | h
  · constructor <;> linarith [mul_nonneg h hx, mul_le_mul_of_nonneg_left hx' h]
  · constructor <;> linarith [mul_nonpos_of_nonpos_of_nonneg h hx, mul_le_mul_of_nonpos_left hx' h]

theorem rounding {s x i : ℝ} (hx : i ≤ x) (hx' : x ≤ i + 1) :
    s * (i + 1 / 2) - |s| / 2 ≤ s * x := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]; linarith only [mul_le_mul_of_nonneg_left hx h]
  · rw [abs_of_nonpos h]; linarith only [mul_le_mul_of_nonpos_left hx' h]

/-- Keep the walls parallel in every slice, even with a sloping roof. -/
theorem Tilt.middle {h : ℝ} {m : ℕ} (A : Tilt h m) (X : ℕ) (b s a : ℝ)
    (hl : h ^ 2 + |s| ≤ b) (hr : h ^ 2 + |s| ≤ b + s * X)
    (hl' : b ≤ 2 * h ^ 2) (hr' : b + s * X ≤ 2 * h ^ 2) :
    Fill (fun x y z => 0 ≤ x ∧ x ≤ X ∧ 0 ≤ y ∧ y ≤ b + s * x ∧
        a ≤ z - A.t * y ∧ z - A.t * y ≤ a + A.W)
      (A.W * area X b s - A.W * X * (|s| / 2 + 10 / h)) := by
  let r (i : ℕ) := A.W * (b + s * ((i : ℝ) + 1 / 2) - |s| / 2 - 10 / h)
  have he : ∑ i ∈ range X, r i = A.W * area X b s - A.W * X * (|s| / 2 + 10 / h) := by
    unfold r
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_mid]
    simp only [sum_const, card_range, nsmul_eq_mul]; ring
  rw [← he]
  apply slices cutX (fun i => (i : ℝ)) (fun _ _ hij => Nat.cast_le.mpr hij)
  intro i hi
  have hi' : (i : ℝ) + 1 ≤ X := by exact_mod_cast hi
  have hn : 0 ≤ (i : ℝ) := by positivity
  have hv := slope_bound hl hr hl' hr' (x := (i : ℝ) + 1 / 2) (by linarith) (by linarith)
  have hg := A.band (g := b + s * ((i : ℝ) + 1 / 2) - |s| / 2)
    (by linarith [abs_nonneg s]) (by linarith [abs_nonneg s]) a
  apply hg.shift i 0 0
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  simp only [add_zero, Nat.cast_add, Nat.cast_one]
  have ho := rounding (s := s) (x := x + i) (i := i) (by linarith) (by linarith)
  exact ⟨⟨by linarith, by linarith, hy, by linarith, hz, hz'⟩, by linarith, by linarith⟩

end SquarePacking.HypercubePacking.CubicWaste
