module

public import SquarePacking.CubePacking.Geometry.MatrixBounds
public import SquarePacking.CubePacking.Geometry.WallScalar

/-! # The width inequality for a section near a wall -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

private theorem same_sign {u v : ℝ} (h : 0 ≤ u * v) :
    |u + v| = |u| + |v| ∧ |u - v| = |(|u| - |v|)| := by
  have hprod : |u| * |v| = u * v := by rw [← abs_mul, abs_of_nonneg h]
  constructor
  · apply (sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    nlinarith only [hprod, sq_abs (u + v), sq_abs u, sq_abs v]
  · apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    nlinarith only [hprod, sq_abs u, sq_abs v]

private theorem mixed {d e p q : ℝ} :
    let L := |d * p + e * q| + |d * q - e * p|
    L = |d| * |p| + |e| * |q| + |(|d| * |q| - |e| * |p|)| ∨
    L = |d| * |q| + |e| * |p| + |(|d| * |p| - |e| * |q|)| := by
  dsimp only
  by_cases h : 0 ≤ d * p * (e * q)
  · have h' : 0 ≤ d * q * (e * p) := by nlinarith only [h]
    left
    rw [(same_sign h).1, (same_sign h').2]
    simp only [abs_mul]
  · have h₁ : 0 ≤ d * p * (-(e * q)) := by linarith only [le_of_not_ge h]
    have h₂ : 0 ≤ d * q * (-(e * p)) := by nlinarith only [le_of_not_ge h]
    have h₃ := (same_sign h₁).2
    have h₄ := (same_sign h₂).1
    simp only [sub_neg_eq_add, abs_neg] at h₃ h₄
    rw [h₃, sub_eq_add_neg (d * q), h₄]
    simp only [abs_mul]
    exact Or.inr (add_comm ..)

private theorem row_width {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    let a := |R 0 l|
    let b := |R 1 l|
    let c := |R 2 l|
    let x := |R 2 j|
    let y := |R 2 k|
    let L := (x ^ 2 + y ^ 2) * (|R 0 j| + |R 0 k|)
    L = a * c * x + b * y + |a * c * y - b * x| ∨ L = a * c * y + b * x + |a * c * x - b * y| := by
  dsimp only
  let u := R 0 j
  let v := R 0 k
  let p := R 2 j
  let q := R 2 k
  let d := u * p + v * q
  let e := u * q - v * p
  have hd : |d| = |R 0 l| * |R 2 l| := by
    have hh := hr.rows 0 2
    rw [sum_three hjk hkl hlj] at hh
    norm_num at hh
    have h : d = -(R 0 l * R 2 l) := by dsimp [d, u, v, p, q]; linarith
    rw [h, abs_neg, abs_mul]
  have he : |e| = |R 1 l| :=
    hr.minor (i := 0) (k := 2) (t := 1) (by decide) (by decide) (by decide) hjk hkl hlj
  have h₁ : d * p + e * q = (p ^ 2 + q ^ 2) * u := by dsimp [d, e]; ring
  have h₂ : d * q - e * p = (p ^ 2 + q ^ 2) * v := by dsimp [d, e]; ring
  have hh := mixed (d := d) (e := e) (p := p) (q := q)
  dsimp only at hh
  rw [h₁, h₂, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ p ^ 2 + q ^ 2 by positivity),
    ← mul_add, hd, he] at hh
  simpa only [sq_abs] using hh

private theorem normalized_wall {C : ℝ} (hC : C ∈ Set.Icc (1 : ℝ) (3 / 2))
    (slack : C + 9 / 16 * (C - 1) ≤ 4 * (rootTwo - 1))
    {a b c s x y w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hab : a ^ 2 + b ^ 2 = s ^ 2) (hcs : c ^ 2 + s ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = s ^ 2)
    (hrow : s ^ 2 * (w - a) = a * c * x + b * y + |a * c * y - b * x|) :
    (a ^ 2 + b ^ 2) * (1 - w / 2) + a * b * (C / 2) ≤
      a / 2 + b * (x + y) / 2 - b * (C / 2) * x * y := by
  let A := a / s
  let B := b / s
  let X := x / s
  let Y := y / s
  have ha' : A * s = a := div_mul_cancel₀ _ hs.ne'
  have hb' : B * s = b := div_mul_cancel₀ _ hs.ne'
  have hx' : X * s = x := div_mul_cancel₀ _ hs.ne'
  have hy' : Y * s = y := div_mul_cancel₀ _ hs.ne'
  have hab' : A ^ 2 + B ^ 2 = 1 := by dsimp [A, B]; field_simp; nlinarith only [hab]
  have hxy' : X ^ 2 + Y ^ 2 = 1 := by dsimp [X, Y]; field_simp; nlinarith only [hxy]
  have hm := wall_scalar_of_bounds hC slack (A := A) (B := B) (X := X) (Y := Y)
    (by positivity) (by positivity) hc hs (by positivity) (by positivity) hab' hcs hxy'
  have herr : a * c * y - b * x = (A * c * Y - B * X) * s ^ 2 := by
    rw [← ha', ← hb', ← hx', ← hy']; ring
  rw [herr, abs_mul, abs_of_nonneg (sq_nonneg s), ← ha', ← hb', ← hx', ← hy'] at hrow
  have he : w - A * s = A * c * X + B * Y + |A * c * Y - B * X| := by
    apply mul_left_cancel₀ (sq_pos_of_pos hs).ne' (a := s ^ 2)
    nlinarith only [hrow]
  rw [hab, ← ha', ← hb', ← hx', ← hy']
  nlinarith only [mul_le_mul_of_nonneg_left hm hs.le, congrArg (fun z : ℝ => s ^ 2 * z) he]

/-- The wall width estimate for a grid of spacing C/2. -/
theorem wall_bound_of_bounds {C : ℝ} (hC : C ∈ Set.Icc (1 : ℝ) (3 / 2))
    (slack : C + 9 / 16 * (C - 1) ≤ 4 * (rootTwo - 1))
    {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    let a := |R 0 l|
    let b := |R 1 l|
    let x := |R 2 j|
    let y := |R 2 k|
    (a ^ 2 + b ^ 2) * margin R 0 + a * b * (C / 2) ≤
      a / 2 + b * (x + y) / 2 - b * (C / 2) * x * y := by
  dsimp only
  let s := Real.sqrt (|R 2 j| ^ 2 + |R 2 k| ^ 2)
  have hs : s ^ 2 = |R 2 j| ^ 2 + |R 2 k| ^ 2 := Real.sq_sqrt (by positivity)
  have hcs := hr.row_sq 2
  have hab := hr.col_sq l
  rw [sum_three hjk hkl hlj] at hcs
  rw [Fin.sum_univ_three] at hab
  have h1 : |R 0 l| ^ 2 + |R 1 l| ^ 2 = s ^ 2 := by simp only [sq_abs] at hs ⊢; linarith
  have h2 : |R 2 l| ^ 2 + s ^ 2 = 1 := by simp only [sq_abs] at hs ⊢; linarith
  rcases (Real.sqrt_nonneg (|R 2 j| ^ 2 + |R 2 k| ^ 2)).eq_or_lt with hz | hp
  · change 0 = s at hz
    have ha : R 0 l = 0 := by nlinarith only [h1, hz, sq_abs (R 0 l), sq_nonneg (|R 1 l|)]
    have hb : R 1 l = 0 := by nlinarith only [h1, hz, sq_abs (R 1 l), sq_nonneg (|R 0 l|)]
    simp [ha, hb]
  have hw : width R 0 - |R 0 l| = |R 0 j| + |R 0 k| := by
    unfold width; rw [sum_three hjk hkl hlj]; ring
  rcases row_width hr hjk hkl hlj with h | h
  · exact normalized_wall hC slack (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp (abs_nonneg _)
      (abs_nonneg _) h1 h2 hs.symm (by rw [hw, hs]; exact h)
  · have he := normalized_wall hC slack (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp
      (abs_nonneg (R 2 k)) (abs_nonneg (R 2 j)) h1 h2 (by linarith only [hs])
      (w := width R 0) (by rw [hw, hs]; exact h)
    unfold margin
    linarith only [he]

theorem wall_bound {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    let a := |R 0 l|
    let b := |R 1 l|
    let x := |R 2 j|
    let y := |R 2 k|
    (a ^ 2 + b ^ 2) * margin R 0 + a * b * halfDiagonal ≤
      a / 2 + b * (x + y) / 2 - b * halfDiagonal * x * y :=
  wall_bound_of_bounds ⟨root_bounds.1, root_bounds.2.1⟩ root_slack hr hjk hkl hlj

end SquarePacking.CubePacking.TwentyTwo
