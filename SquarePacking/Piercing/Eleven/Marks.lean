module

public import SquarePacking.CubePacking.Geometry.Sections

/-! # The eight corners and three edge midpoints

Relative to the container centre, the midpoints sum to zero. On opposite
faces they lie on edges in different directions. Both properties survive
any permutation and reflection of the coordinates.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Eleven

open HypercubePacking

/-- The two edge directions visible on the two faces perpendicular to the first axis. -/
def Cross (y z v w : ℝ) : Prop :=
  (y = 0 ∧ |z| = 0.354 ∧ |v| = 0.354 ∧ w = 0) ∨
  (|y| = 0.354 ∧ z = 0 ∧ v = 0 ∧ |w| = 0.354)

/-- A hypothetical missed configuration, in a chosen order of the axes.
The first two midpoints belong to the positive and negative first faces. -/
structure Miss (R : Mat) (X Y Z : ℝ) : Prop where
  corners : ∀ x y z : ℝ, |x| = 0.354 → |y| = 0.354 → |z| = 0.354 →
    ¬Inside R (X - x) (Y - y) (Z - z)
  midpoints : ∃ y z v w : ℝ, Cross y z v w ∧
    ¬Inside R (X - 0.354) (Y - y) (Z - z) ∧
    ¬Inside R (X + 0.354) (Y - v) (Z - w) ∧
    ¬Inside R X (Y + (y + v)) (Z + (z + w))

abbrev Label := (Axis → Bool) ⊕ Axis

/-- Row i gives the edge midpoint whose i-th coordinate is zero. -/
def edge : Axis → Axis → ℝ :=
  ![![0, -0.354, 0.354], ![-0.354, 0, -0.354], ![0.354, 0.354, 0]]

/-- The container is [0, 2.708]³, so its centre has each coordinate 1.354. -/
def mark : Label → HypercubePacking.Point 3
  | .inl v => fun i => 1.354 + (if v i then 0.354 else -0.354)
  | .inr k => fun i => 1.354 + edge k i

theorem card_label : Fintype.card Label = 11 := by
  simp [Label, Axis]

private theorem edge_diag (i : Axis) : edge i i = 0 := by
  fin_cases i <;> rfl

private theorem edge_size {i j : Axis} (hne : i ≠ j) : |edge i j| = 0.354 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [edge]

private theorem edge_sum (p : Equiv.Perm Axis) (i : Axis) :
    edge (p 0) i + edge (p 1) i + edge (p 2) i = 0 := by
  have h := Equiv.sum_comp p fun j => edge j i
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  rw [h]
  fin_cases i <;> norm_num [edge]

variable {q : UnitCube 3} {s : Axis → ℝ}

/-- Permute axes after choosing a reflection independently along each one. -/
theorem miss_of_no_mark (missing : ∀ k, mark k ∉ q.closedTile)
    (p : Equiv.Perm Axis) (hs : ∀ i, |s i| = 1) (C : Axis → ℝ)
    (hc : ∀ i, C i = s i * (q.center i - 1.354)) :
    Miss (signedRows q.heightRow p s) (C (p 0)) (C (p 1)) (C (p 2)) := by
  have miss (k : Label) (a : Axis → ℝ) (ha : ∀ i, a i = s (p i) * (mark k (p i) - 1.354)) :
      ¬ Inside (signedRows q.heightRow p s)
        (C (p 0) - a 0) (C (p 1) - a 1) (C (p 2) - a 2) := by
    intro hit
    apply missing k
    apply mem_of_signed_inside p s (fun i => C (p i) - a i) _ hit
    intro i
    rw [ha, hc]
    have hsq : s (p i) ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    linear_combination (q.center (p i) - mark k (p i)) * hsq
  constructor
  · intro x y z hx hy hz
    let a : Axis → ℝ := ![x, y, z]
    have ha (i) : |a i| = 0.354 := by fin_cases i <;> assumption
    let v : Axis → Bool := fun i => decide (0 ≤ s i * a (p.symm i))
    refine miss (.inl v) a ?_
    intro i
    have hv : |s (p i) * a i| = 0.354 := by rw [abs_mul, hs, one_mul, ha]
    have e : (if v (p i) then (0.354 : ℝ) else -0.354) = s (p i) * a i := by
      simp only [v, Equiv.symm_apply_apply, decide_eq_true_eq]
      split
      · next h => rw [abs_of_nonneg h] at hv; exact hv.symm
      · next h => rw [abs_of_neg (lt_of_not_ge h)] at hv; linarith
    simp only [mark, e, add_sub_cancel_left, ← mul_assoc, ← sq, ← sq_abs (s (p i)), hs,
      one_pow, one_mul]
  · let m (j i : Axis) := s (p i) * edge (p j) (p i)
    have missMid (j) := miss (.inr (p j)) (m j) (by simp [mark, m])
    have diag (i) : m i i = 0 := by simp [m, edge_diag]
    have size {i j} (h : i ≠ j) : |m i j| = 0.354 := by
      unfold m
      rw [abs_mul, hs, one_mul, edge_size (p.injective.ne h)]
    have total (i) : m 0 i + m 1 i + m 2 i = 0 := by
      unfold m
      rw [← mul_add, ← mul_add, edge_sum, mul_zero]
    have a := total 0
    rw [diag 0] at a
    have b : 0 - m 0 1 = m 1 1 + m 2 1 := by linarith only [total 1]
    have c : 0 - m 0 2 = m 1 2 + m 2 2 := by linarith only [total 2]
    have mid := missMid 0
    rw [diag 0, sub_zero, sub_eq_add_neg _ (m 0 1), sub_eq_add_neg _ (m 0 2),
      ← zero_sub (m 0 1), ← zero_sub (m 0 2), b, c] at mid
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 0.354)).mp (size (by decide : (1 : Axis) ≠ 0))
        with pos | neg
    · have hn : m 2 0 = -0.354 := by linarith
      refine ⟨m 1 1, m 1 2, m 2 1, m 2 2, .inl ⟨diag 1, size (by decide),
        size (by decide), diag 2⟩, ?_, ?_, mid⟩
      · simpa only [pos] using missMid 1
      · simpa only [hn, sub_neg_eq_add] using missMid 2
    · have hp : m 2 0 = 0.354 := by linarith
      refine ⟨m 2 1, m 2 2, m 1 1, m 1 2, .inr ⟨size (by decide), diag 2,
        diag 1, size (by decide)⟩, ?_, ?_, ?_⟩
      · simpa only [hp] using missMid 2
      · simpa only [neg, sub_neg_eq_add] using missMid 1
      · rwa [add_comm (m 2 1), add_comm (m 2 2)]

end SquarePacking.Piercing.Eleven
