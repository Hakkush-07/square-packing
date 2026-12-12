module

public import SquarePacking.Piercing.Planar.Triangle.Endpoints
public import SquarePacking.Piercing.Planar.Triangle.Interpolation
public import SquarePacking.Piercing.Planar.Triangle.Minorants

/-! # The four upper-branch estimates

Interpolate between the certified endpoints using an affine lower bound
for G on each interval. The two pieces of D meet at x = 1/2.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Set

namespace Table
variable {b q k x y t : ℝ}

private theorem affine {a c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h₁ : k < approx b q x a) (h₂ : k < approx b q y c) :
    k < approx b q (mix t x y) (mix t a c) := by
  have h := mix_gt ht h₁ h₂
  have hB := B_mix ht hx hy a c
  have hf := F_mix ht ha hc
  unfold approx at *
  unfold mix at h hB hf ⊢
  linarith only [h, hB, hf]

private theorem isosceles (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (h₁ : k < approx b q x (H x)) (h₂ : k < approx b q y (H y)) :
    k < approx b q (mix t x y) (H (mix t x y)) := by
  have lo := mix_nonneg ht hx.1 hy.1
  have hi := (mix_mono ht hx.2 hy.2).trans_eq (mix_same _ _)
  rw [approx, B_at_H hx.1 hx.2] at h₁
  rw [approx, B_at_H hy.1 hy.2] at h₂
  rw [approx, B_at_H lo hi]
  have h := mix_gt ht h₁ h₂
  have hj := J_H_mix ht hx hy
  unfold J mix at hj
  unfold mix at h ⊢
  linarith only [h, hj]

private theorem interpolate (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hd : y ≤ 0.5 ∨ 0.5 ≤ x) (hxy : x ≤ y) (h₁ : Row b q k x) (h₂ : Row b q k y) :
    Row b q k (mix t x y) := by
  obtain ⟨h₁d, h₁m, h₁p, h₁h⟩ := h₁
  obtain ⟨h₂d, h₂m, h₂p, h₂h⟩ := h₂
  have hx' := hx.1
  have hy' := hy.1
  refine ⟨?_, ?_, ?_, isosceles ht hx hy h₁h h₂h⟩
  · have e : D (mix t x y) = mix t (D x) (D y) := by
      rcases hd with le | ge
      · have h := (mix_mono ht hxy le_rfl).trans_eq (mix_same _ _)
        unfold D
        rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
        unfold mix
        ring
      · have h := (mix_same t x).ge.trans (mix_mono ht le_rfl hxy)
        unfold D
        rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
          mix_same]
    rw [e]
    exact affine ht hx' hy' (by unfold D; positivity) (by unfold D; positivity) h₁d h₂d
  · rw [show nonnegThreshold (mix t x y) = mix t (nonnegThreshold x) (nonnegThreshold y) by
      unfold nonnegThreshold mix; ring]
    exact affine ht hx' hy' (by unfold nonnegThreshold; positivity)
      (by unfold nonnegThreshold; positivity) h₁m h₂m
  · rw [show positiveThreshold (mix t x y) = mix t (positiveThreshold x) (positiveThreshold y) by
      unfold positiveThreshold mix; ring]
    exact affine ht hx' hy' (by unfold positiveThreshold; positivity)
      (by unfold positiveThreshold; positivity) h₁p h₂p

def Estimates (x k : ℝ) : Prop :=
  0.580 < upperBranch x (D x) ∧
  0.580 < upperBranch x (nonnegThreshold x) ∧
  0.567 < upperBranch x (positiveThreshold x) ∧
  k < upperBranch x (H x)

private theorem estimates {z : ℝ} (h₁ : Row b q k x) (h₂ : Row b q k y)
    (lx : 0 ≤ x) (hy : y ≤ 1) (hd : y ≤ 0.5 ∨ 0.5 ≤ x)
    (left : x ≤ z) (right : z ≤ y) (hg : b - q * z ≤ G z) : Estimates z k := by
  have step : Row b q k z := by
    obtain ⟨t, ht, rfl⟩ := mix_exists left right
    exact interpolate ht ⟨lx, left.trans (right.trans hy)⟩ ⟨lx.trans (left.trans right), hy⟩
      hd (left.trans right) h₁ h₂
  have le (A) : approx b q z A ≤ upperBranch z A := by
    unfold approx upperBranch
    linarith only [hg]
  exact ⟨step.1.trans_le (le _), step.2.1.trans_le (le _), step.2.2.1.trans_le (le _),
    step.2.2.2.trans_le (le _)⟩

theorem high (hx : 0.44 ≤ x) (hx' : x ≤ 1) : Estimates x 0.567 := by
  have hg : 0 - 0 * x ≤ G x := by simpa [G] using g_nonneg (Real.sqrt (1 + x))
  rcases le_total x 0.5 with h | h
  · exact estimates row4a row4b (by norm_num) (by norm_num) (.inl le_rfl) hx h hg
  · exact estimates row4b row5b (by norm_num) le_rfl (.inr le_rfl) h hx' hg

theorem all (hx : 0 ≤ x) (hx' : x ≤ 1) : Estimates x 0.555 := by
  rcases le_total x 0.11 with h | h
  · exact estimates row1a row1b le_rfl (by norm_num) (by norm_num) hx h (G_first hx hx')
  rcases le_total x 0.25 with h' | h'
  · exact estimates row2a row2b (by norm_num) (by norm_num) (by norm_num) h h' (G_second hx hx')
  rcases le_total x 0.44 with h'' | h''
  · exact estimates row3a row3b (by norm_num) (by norm_num) (by norm_num) h' h'' (G_third hx hx')
  obtain ⟨a, b, c, d⟩ := high h'' hx'
  exact ⟨a, b, c, lt_trans (by norm_num) d⟩

end Table

end SquarePacking.Piercing.Planar
