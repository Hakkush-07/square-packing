module

public import SquarePacking.Geometry.ContactChain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Metric and interval estimates for the local Göbel obstruction -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real Set MeasureTheory

/-- Euclidean tolerance on the plane. The ambient product norm is the maximum norm. -/
def Near (p q : Point) (r : ℝ) : Prop :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ r ^ 2

/-- The point with affine parameter `t` on the line through `p` and `q`. -/
def along (p q : Point) (t : ℝ) : Point :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

theorem Near.symm {p q : Point} {r : ℝ} (h : Near p q r) : Near q p r := by
  unfold Near at *
  linarith only [h]

theorem Near.trans {p q z : Point} {r s : ℝ} (h : Near p q r) (k : Near q z s)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : Near p z (r + s) := by
  unfold Near at *
  have cross : (p.1 - q.1) * (q.1 - z.1) + (p.2 - q.2) * (q.2 - z.2) ≤ r * s := by
    apply (abs_le_of_sq_le_sq' _ (mul_nonneg hr hs)).2
    have h' := mul_le_mul h k (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith only [h', sq_nonneg ((p.1 - q.1) * (q.2 - z.2) - (p.2 - q.2) * (q.1 - z.1))]
  linarith only [h, k, cross]

theorem Near.along {p q p₀ q₀ : Point} {r t : ℝ} (hp : Near p p₀ r) (hq : Near q q₀ r)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Near (Goebel.along p q t) (Goebel.along p₀ q₀ t) r := by
  simp only [Near, Goebel.along] at *
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hq ht.1, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (add_nonneg (sq_nonneg ((p.1 - p₀.1) - (q.1 - q₀.1)))
        (sq_nonneg ((p.2 - p₀.2) - (q.2 - q₀.2))))]

theorem Near.coords {p q : Point} {r : ℝ} (h : Near p q r) (hr : 0 ≤ r) :
    |p.1 - q.1| ≤ r ∧ |p.2 - q.2| ≤ r := by
  unfold Near at h
  exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) hr,
    abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) hr⟩

theorem axes_sq (q : UnitSquare) (p z : Point) :
    ((q.coord p).1 - (q.coord z).1) ^ 2 + ((q.coord p).2 - (q.coord z).2) ^ 2 =
    (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2 := by
  simp only [UnitSquare.coord]
  linear_combination ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) * sin_sq_add_cos_sq q.angle

theorem tilt_bounds {θ : ℝ} (h : |θ| ≤ π / 90) :
    |sin θ| ≤ 0.035 ∧ 0.999 ≤ cos θ ∧ 1 - cos θ ≤ 0.035 ^ 2 / 2 := by
  have ha : |θ| ≤ 0.035 := by linarith [pi_lt_d2]
  have hsq := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  exact ⟨abs_sin_le_abs.trans ha, by linarith [one_sub_sq_div_two_le_cos (x := θ)],
    by linarith [one_sub_sq_div_two_le_cos (x := θ)]⟩

/-- Disjoint open chords of lengths at least `d` in a common interval. -/
theorem count_chords {n : ℕ} {l r : Fin n → ℝ} {A B d : ℝ}
    (order : A ≤ B) (width : ∀ i, d ≤ r i - l i)
    (subset : ∀ i, Ioo (l i) (r i) ⊆ Icc A B)
    (apart : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) :
    n * d ≤ B - A := by
  have hd : PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (fun i => Ioo (l i) (r i)) :=
    fun _ _ _ _ h => apart h
  calc
    n * d = ∑ _i : Fin n, d := by simp
    _ ≤ ∑ i : Fin n, volume.real (Ioo (l i) (r i)) := by
      apply Finset.sum_le_sum
      exact fun i _ => (width i).trans (by rw [volume_real_Ioo]; exact le_max_left ..)
    _ = volume.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), Ioo (l i) (r i)) := by
      rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
        (fun _ _ => measure_Ioo_lt_top.ne)]
    _ ≤ volume.real (Icc A B) :=
      measureReal_mono (iUnion₂_subset fun i _ => subset i) measure_Icc_lt_top.ne
    _ = B - A := volume_real_Icc_of_le order

end SquarePacking.Goebel
