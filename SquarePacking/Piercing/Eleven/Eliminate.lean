module

public import SquarePacking.Piercing.Eleven.Diagonal
public import SquarePacking.Piercing.Eleven.Interior
public import SquarePacking.Piercing.Eleven.Near
public import SquarePacking.Piercing.Eleven.Opposite
public import SquarePacking.Piercing.Eleven.Outer

/-! # Excluding repeated violations of one slab

A face diagonal can be too long for the grid argument alone. A violation
at both ends forces a nearly diagonal tile axis. Rotate the last two rows
of the frame so that the midpoint estimates can be applied in that basis.
-/

@[expose] public section
noncomputable section

open SquarePacking.CubePacking.TwentyTwo

namespace SquarePacking.Piercing.Eleven

variable {R : Mat} {X Y Z x : ℝ}

private theorem Miss.inner (m : Miss R X Y Z) (hr : IsFrame R)
    (hx : |X| ≤ 0.354) (hy : |Y| ≤ 0.354) (hz : |Z| ≤ 0.354)
    {j : Axis} (hn : 0.9987 < |turn R 1 j|) (hu : |north Y Z| < 0.045) : False := by
  obtain ⟨_, _, _, _, hn₁, ht₁, hn₂, ht₂, h₁, h₂, h₃⟩ := m.midpoints_turn
  exact near_inner (turn_frame hr) hn g_bounds.1 g_bounds.2 hx hu (east_bound hy hz)
    m.vertices_turn hn₁ ht₁ hn₂ ht₂ h₁ h₂ h₃

/-- The common first offset of two vertices on a face. The outer case
uses the face closest to the tile centre. -/
def FaceCase (R : Mat) (X x : ℝ) : Prop :=
  (|X| ≤ 0.354 ∧ |x| ≤ 0.708) ∨ (x = X - 0.354 ∧ |x| ≤ margin R 0)

private theorem Miss.opposite (m : Miss R X Y Z) (hr : IsFrame R)
    (hf : FaceCase R X x) (hy : |Y| ≤ 0.354) (hz : |Z| ≤ 0.354) (j : Axis)
    (ha : 1 / 2 < |slab R x (Y + 0.354) (Z + 0.354) j|)
    (hb : 1 / 2 < |slab R x (Y - 0.354) (Z - 0.354) j|)
    (hd : 1 < |slab R x (Y + 0.354) (Z + 0.354) j - slab R x (Y - 0.354) (Z - 0.354) j|) :
    False := by
  have hplus : slab (turn R) x (north Y Z + g) (east Y Z) j =
      slab R x (Y + 0.354) (Z + 0.354) j := by
    rw [← slab_turn R x (Y + 0.354) (Z + 0.354) j]
    congr 1 <;> simp only [north, east, g] <;> ring
  have hminus : slab (turn R) x (north Y Z - g) (east Y Z) j =
      slab R x (Y - 0.354) (Z - 0.354) j := by
    rw [← slab_turn R x (Y - 0.354) (Z - 0.354) j]
    congr 1 <;> simp only [north, east, g] <;> ring
  rw [← hplus] at ha hd
  rw [← hminus] at hb hd
  obtain ⟨hn, hi, ho⟩ := opposite_bounds (turn_frame hr) g_bounds.1 g_bounds.2
    (turn_sq hy hz) j ha hb hd
  rcases hf with ⟨hx, hu⟩ | ⟨rfl, hh⟩
  · exact m.inner hr hx hy hz hn (hi hu)
  · obtain ⟨_, _, _, _, hn₁, ht₁, _, _, h₁, _, _⟩ := m.midpoints_turn
    apply h₁
    exact near_outer (turn_frame hr) hn g_bounds.1 g_bounds.2 hh
      (ho (by linarith only [hh, (hr.margin_bounds 0).2])) (east_bound hy hz)
      (fun t ht => m.vertices_turn 0.354 t (by norm_num) ht) hn₁ ht₁

/-- A repeated violation along an edge through the nearest vertex forces
the same nearly diagonal orientation as an opposite pair. -/
theorem Miss.axial (m : Miss R X Y Z) (hr : IsFrame R)
    (hx : -0.354 ≤ X ∧ X ≤ 0) (hy : -0.354 ≤ Y ∧ Y ≤ 0) (hz : -0.354 ≤ Z ∧ Z ≤ 0)
    (j : Axis) (ha : 1 / 2 < |slab R (X + 0.354) (Y + 0.354) (Z + 0.354) j|)
    (hb : 1 / 2 < |slab R (X - 0.354) (Y + 0.354) (Z + 0.354) j|) : False := by
  obtain ⟨h, hy', hz'⟩ := axial_same hr (x := X + 0.354) (y := Y + 0.354) (z := Z + 0.354)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    j ha (by rwa [show X + 0.354 - 0.708 = X - 0.354 by ring])
  have hn : 0.9987 < |turn R 1 j| := by
    change 0.9987 < |halfDiagonal * (R 1 j + R 2 j)|
    rw [abs_mul, abs_of_pos half_pos]
    have t : 0.7071 ≤ halfDiagonal :=
      (sq_le_sq₀ (by norm_num) half_pos.le).mp (by rw [half_sq]; norm_num)
    linarith only [h, mul_le_mul_of_nonneg_right t (abs_nonneg (R 1 j + R 2 j))]
  refine m.inner hr (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) hn ?_
  have hh : halfDiagonal ≤ 1 :=
    (sq_le_sq₀ half_pos.le zero_le_one).mp (by rw [half_sq]; norm_num)
  rw [north, abs_mul, abs_of_pos half_pos]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hh) ?_
  rw [abs_lt]
  constructor <;> linarith

/-- Reflect the second coordinate to exchange the two face diagonals. -/
theorem Miss.opposite_other (m : Miss R X Y Z) (hr : IsFrame R)
    (hf : FaceCase R X x) (hy : |Y| ≤ 0.354) (hz : |Z| ≤ 0.354) (j : Axis)
    (ha : 1 / 2 < |slab R x (Y - 0.354) (Z + 0.354) j|)
    (hb : 1 / 2 < |slab R x (Y + 0.354) (Z - 0.354) j|)
    (hd : 1 < |slab R x (Y - 0.354) (Z + 0.354) j - slab R x (Y + 0.354) (Z - 0.354) j|) :
    False := by
  let s : Axis → ℝ := ![1, -1, 1]
  let R' := signedRows R (Equiv.refl _) s
  have hr' : IsFrame R' := hr.signed_permutation _ (by intro i; fin_cases i <;> norm_num [s])
  have flip (a b c : ℝ) (i : Axis) : slab R' a (-b) c i = slab R a b c i := by
    simp [R', s, signedRows, slab]
  have unflip {a b b' c : ℝ} (e : b' = -b) (h : Inside R' a b' c) : Inside R a b c := by
    subst b'
    intro i
    change |slab R a b c i| ≤ 1 / 2
    rw [← flip]
    exact h i
  have m' : Miss R' X (-Y) Z := by
    constructor
    · intro a b c ha hb hc h
      exact m.corners a (-b) c ha (by rwa [abs_neg]) hc (unflip (by ring) h)
    · obtain ⟨y, z, v, w, cross, h₁, h₂, h₃⟩ := m.midpoints
      refine ⟨-y, z, -v, w, ?_, fun h => h₁ (unflip (by ring) h),
        fun h => h₂ (unflip (by ring) h), fun h => h₃ (unflip (by ring) h)⟩
      simpa only [Cross, abs_neg, neg_eq_zero] using cross
  have hf' : FaceCase R' X x := by
    have he : margin R' 0 = margin R 0 := by simp [margin, width, signedRows, R', s]
    rwa [FaceCase, he]
  apply m'.opposite hr' hf' (by rwa [abs_neg]) hz j <;>
    simp only [show -Y + 0.354 = -(Y - 0.354) by ring,
      show -Y - 0.354 = -(Y + 0.354) by ring, flip] <;> assumption

/-- If exactly one coordinate lies outside the grid, the four vertices on
the near face force opposite violations on one of its two diagonals. -/
theorem Miss.outer (m : Miss R X Y Z) (hr : IsFrame R)
    (hx : 0 ≤ X - 0.354) (hu : X - 0.354 ≤ margin R 0)
    (hy : -0.354 ≤ Y) (hY : Y ≤ 0) (hz : -0.354 ≤ Z) (hZ : Z ≤ 0) : False := by
  have dy : Y + 0.354 - 0.708 = Y - 0.354 := by ring
  have dz : Z + 0.354 - 0.708 = Z - 0.354 := by ring
  have h := outer_opposite hr hx hu (p := Y + 0.354) (q := Z + 0.354)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by simpa only [sub_neg_eq_add] using
      m.corners 0.354 (-0.354) (-0.354) (by norm_num) (by norm_num) (by norm_num))
    (by simpa only [dy, sub_neg_eq_add] using
      m.corners 0.354 0.354 (-0.354) (by norm_num) (by norm_num) (by norm_num))
    (by simpa only [dz, sub_neg_eq_add] using
      m.corners 0.354 (-0.354) 0.354 (by norm_num) (by norm_num) (by norm_num))
    (by rw [dy, dz]; exact m.corners _ _ _ (by norm_num) (by norm_num) (by norm_num))
  rw [dy, dz] at h
  have hf : FaceCase R X (X - 0.354) := .inr ⟨rfl, by rwa [abs_of_nonneg hx]⟩
  have ay : |Y| ≤ 0.354 := abs_le.mpr ⟨hy, by linarith⟩
  have az : |Z| ≤ 0.354 := abs_le.mpr ⟨hz, by linarith⟩
  obtain ⟨j, ⟨a, b, d⟩ | ⟨a, b, d⟩⟩ := h
  · exact m.opposite hr hf ay az j a b d
  · exact m.opposite_other hr hf ay az j a b d

end SquarePacking.Piercing.Eleven
