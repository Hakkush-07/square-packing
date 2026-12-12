module

public import SquarePacking.Piercing.Eleven.Marks

/-! # The two diagonals of a face

In the diagonal coordinates the four vertices of a face form an axial
cross, while the selected edge midpoint has both coordinates of size g / 2.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Eleven

def g := halfDiagonal * 0.708

def north (y z : ℝ) := halfDiagonal * (y + z)
def east (y z : ℝ) := halfDiagonal * (y - z)

def turn (R : Mat) : Mat := fun i j =>
  ![R 0 j, north (R 1 j) (R 2 j), east (R 1 j) (R 2 j)] i

theorem g_bounds : 0.5 < g ∧ g < 0.50064 := by
  have h : 0 < g := mul_pos half_pos (by norm_num)
  have hsq : g ^ 2 = 0.250632 := by rw [g, mul_pow, half_sq]; norm_num
  constructor
  · exact (sq_lt_sq₀ (by norm_num) h.le).mp (by rw [hsq]; norm_num)
  · exact (sq_lt_sq₀ h.le (by norm_num)).mp (by rw [hsq]; norm_num)

private theorem dot (a b c d : ℝ) :
    north a b * north c d + east a b * east c d = a * c + b * d := by
  unfold north east
  linear_combination 2 * (a * c + b * d) * half_sq

variable {R : Mat} {X Y Z : ℝ}

theorem turn_frame (hr : IsFrame R) : IsFrame (turn R) := by
  apply (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp
  apply (Matrix.mem_orthogonalGroup_iff Axis ℝ).mpr
  ext i k
  have h := hr.cols i k
  rw [Fin.sum_univ_three, add_assoc] at h
  change (∑ j, turn R j i * turn R j k) = (1 : Mat) i k
  rw [Fin.sum_univ_three, Matrix.one_apply]
  change R 0 i * R 0 k + north (R 1 i) (R 2 i) * north (R 1 k) (R 2 k) +
    east (R 1 i) (R 2 i) * east (R 1 k) (R 2 k) = _
  rwa [add_assoc, dot]

theorem slab_turn (R : Mat) (x y z : ℝ) (i : Axis) :
    slab (turn R) x (north y z) (east y z) i = slab R x y z i := by
  change R 0 i * x + north (R 1 i) (R 2 i) * north y z +
    east (R 1 i) (R 2 i) * east y z = _
  rw [add_assoc, dot, slab, add_assoc]

theorem turn_sq (hy : |Y| ≤ 0.354) (hz : |Z| ≤ 0.354) :
    north Y Z ^ 2 + east Y Z ^ 2 ≤ g ^ 2 := by
  have h := dot Y Z Y Z
  rw [g, mul_pow, half_sq]
  nlinarith only [h, sq_abs Y, sq_abs Z, pow_le_pow_left₀ (abs_nonneg _) hy 2,
    pow_le_pow_left₀ (abs_nonneg _) hz 2]

theorem east_bound (hy : |Y| ≤ 0.354) (hz : |Z| ≤ 0.354) : |east Y Z| ≤ g := by
  apply (sq_le_sq₀ (abs_nonneg _) (by linarith only [g_bounds.1])).mp
  rw [sq_abs]
  linarith only [turn_sq hy hz, sq_nonneg (north Y Z)]

private theorem inside_turn {x y z : ℝ}
    (hit : Inside (turn R) x (north Y Z - north y z) (east Y Z - east y z)) :
    Inside R x (Y - y) (Z - z) := by
  have hn : north Y Z - north y z = north (Y - y) (Z - z) := by unfold north; ring
  have ht : east Y Z - east y z = east (Y - y) (Z - z) := by unfold east; ring
  rw [hn, ht] at hit
  intro i
  change |slab R x (Y - y) (Z - z) i| ≤ 1 / 2
  rw [← slab_turn]
  exact hit i

theorem Miss.vertices_turn (m : Miss R X Y Z) (x t : ℝ) (hx : |x| = 0.354) (ht : |t| = g) :
    ¬Inside (turn R) (X - x) (north Y Z) (east Y Z - t) := by
  have hg : 0 ≤ g := by linarith only [g_bounds.1]
  obtain ⟨y, hy, he⟩ : ∃ y : ℝ, |y| = 0.354 ∧ east y (-y) = t := by
    rcases (abs_eq hg).mp ht with h | h
    · exact ⟨0.354, by norm_num, by rw [h, g, east]; ring⟩
    · exact ⟨-0.354, by norm_num, by rw [h, g, east]; ring⟩
  intro hit
  refine m.corners x y (-y) hx hy (by rwa [abs_neg]) (inside_turn ?_)
  simpa only [he, show north y (-y) = 0 by simp [north], sub_zero] using hit

private theorem sizes {y z : ℝ} (h : y = 0 ∧ |z| = 0.354 ∨ |y| = 0.354 ∧ z = 0) :
    |north y z| = g / 2 ∧ |east y z| = g / 2 := by
  unfold north east g
  rw [abs_mul, abs_mul, abs_of_pos half_pos]
  rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> simp [h] <;> ring

/-- The projections of the two opposite midpoints onto the face diagonals.
If the east coordinates agree, the third midpoint lies on the east axis. -/
theorem Miss.midpoints_turn (m : Miss R X Y Z) :
    ∃ n t n' t' : ℝ, |n| = g / 2 ∧ |t| = g / 2 ∧ |n'| = g / 2 ∧ |t'| = g / 2 ∧
      ¬Inside (turn R) (X - 0.354) (north Y Z - n) (east Y Z - t) ∧
      ¬Inside (turn R) (X + 0.354) (north Y Z - n') (east Y Z - t') ∧
      (t = t' → ¬Inside (turn R) X (north Y Z) (east Y Z + (t + t'))) := by
  obtain ⟨y, z, v, w, cross, first, second, third⟩ := m.midpoints
  have h1 : y = 0 ∧ |z| = 0.354 ∨ |y| = 0.354 ∧ z = 0 := by
    rcases cross with h | h
    · exact .inl ⟨h.1, h.2.1⟩
    · exact .inr ⟨h.1, h.2.1⟩
  have h2 : v = 0 ∧ |w| = 0.354 ∨ |v| = 0.354 ∧ w = 0 := by
    rcases cross with h | h
    · exact .inr h.2.2
    · exact .inl h.2.2
  exact ⟨_, _, _, _, (sizes h1).1, (sizes h1).2, (sizes h2).1, (sizes h2).2,
    fun hit => first (inside_turn hit), fun hit => second (inside_turn hit), by
      intro he hit
      have hn : north (-(y+v)) (-(z+w)) = 0 := by
        unfold east at he
        unfold north
        rcases cross with ⟨rfl, _, _, rfl⟩ | ⟨_, rfl, rfl, _⟩ <;> linarith only [he]
      have ht : east (-(y+v)) (-(z+w)) = -(east y z + east v w) := by unfold east; ring
      apply third
      rw [← sub_neg_eq_add, ← sub_neg_eq_add Z]
      apply inside_turn
      rwa [hn, ht, sub_zero, sub_neg_eq_add]⟩

/-- A missed face midpoint keeps the centre away from the centre of that face. -/
theorem Miss.away (m : Miss R X Y Z) (hr : IsFrame R)
    (hx : |X + 0.354| ≤ 0.01) (hy : |Y| ≤ 0.01) (hz : |Z| ≤ 0.01) : False := by
  obtain ⟨y, z, v, w, cross, _, miss, _⟩ := m.midpoints
  have hv : |v| ≤ 0.354 := by
    rcases cross with h | h
    · exact h.2.2.1.le
    · rw [h.2.2.1]; norm_num
  have hw : |w| ≤ 0.354 := by
    rcases cross with h | h
    · rw [h.2.2.2]; norm_num
    · exact h.2.2.2.le
  have h : v = 0 ∨ w = 0 := cross.elim (fun h => .inr h.2.2.2) (fun h => .inl h.2.2.1)
  have bound {r a : ℝ} (hr : |r| ≤ a) : r ^ 2 ≤ a ^ 2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hr 2)
  apply miss
  apply inside_ball hr
  rcases h with rfl | rfl
  · rw [sub_zero]
    linarith only [bound hx, bound hy, bound ((abs_sub _ _).trans (add_le_add hz hw))]
  · rw [sub_zero]
    linarith only [bound hx, bound hz, bound ((abs_sub _ _).trans (add_le_add hy hv))]

end SquarePacking.Piercing.Eleven
