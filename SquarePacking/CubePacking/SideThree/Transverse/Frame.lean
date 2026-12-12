module

public import SquarePacking.CubePacking.SideThree.Transverse.Cases
public import SquarePacking.CubePacking.SideThree.Patch.Signed

/-! # The orientation parameters for a pair of violated columns -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
open Patch

private theorem perpendicular {A B m n : ℝ} (hu : A ^ 2 + B ^ 2 = 1)
    (hv : m ^ 2 + n ^ 2 = 1) (ho : A * m + B * n = 0) :
    ∃ e : Bool, m = signOf e * B ∧ n = -(signOf e * A) := by
  have h : (m * B - n * A) ^ 2 = 1 := by
    linear_combination (m ^ 2 + n ^ 2) * hu + hv - (A * m + B * n) * ho
  obtain ⟨e, he⟩ : ∃ e : Bool, signOf e = m * B - n * A := by
    rcases sq_eq_one_iff.mp h with he | he
    · exact ⟨true, he.symm⟩
    · exact ⟨false, he.symm⟩
  refine ⟨e, ?_⟩
  rw [he]
  constructor
  · linear_combination A * ho - m * hu
  · linear_combination B * ho - n * hu

/-- The unused column is first in the polynomial test and last in the matrix. -/
def order : Axis → Axis := ![2, 0, 1]

structure Rows (R : Mat) (r : Rotation) (e : Bool) : Prop where
  x : ∀ i, R 0 (order i) = r.x i
  y : ∀ i, R 1 (order i) = signOf e * r.y i
  z : ∀ i, R 2 (order i) = r.z i

theorem normal {R : Mat} (hr : IsFrame R) (ha : 0 ≤ R 2 0) (hb : 0 ≤ R 2 1)
    (hp : 0 < R 2 0 ^ 2 + R 2 1 ^ 2)
    (hc : 0 ≤ R 2 2) (hx : 0 ≤ R 0 2) (hm : 0 ≤ R 2 0 * R 0 1 - R 2 1 * R 0 0) :
    ∃ r e, 0 < r.s ∧ Rows R r e := by
  obtain ⟨p⟩ := Oblique.parameters_of_sq (R := xy R) (hr.reindex _ _) ha hb hc hp
  have h₀ : R 2 0 = p.s * p.U := p.first
  have h₁ : R 2 1 = p.s * p.V := p.second
  have h₂ : R 2 2 = p.c := p.third
  have h₃ : R 0 2 = -(p.s * p.D) := p.unused
  have h₄ : p.U * R 0 1 - p.V * R 0 0 = p.L := p.minor
  have h₅ : R 0 0 = p.c * p.D * p.U - p.L * p.V := p.one
  have h₆ : R 0 1 = p.c * p.D * p.V + p.L * p.U := p.two
  have hd : p.D ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ p.pos
    linarith only [h₃, hx]
  have hl : 0 ≤ p.L := by
    apply nonneg_of_mul_nonneg_right _ p.pos
    rw [h₀, h₁] at hm
    rw [← h₄]
    linarith only [hm]
  have dl := p.dl
  rw [abs_of_nonpos hd, abs_of_nonneg hl] at dl
  let r : Rotation := ⟨-p.D, p.L, p.U, p.V, p.c, p.s, dl, p.uv, p.cs⟩
  let m := R 1 2 / p.s
  let n := p.U * R 1 1 - p.V * R 1 0
  have em : R 1 2 = p.s * m := (mul_div_cancel₀ _ p.pos.ne').symm
  have en : |p.s * n| = |R 0 2| := by
    unfold n
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← h₀, ← h₁]
    exact hr.minor (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have mn : m ^ 2 + n ^ 2 = 1 := by
    have col := hr.col_sq 2
    rw [Fin.sum_univ_three, h₂] at col
    apply mul_left_cancel₀ (sq_pos_of_pos p.pos).ne'
    rw [mul_add, ← mul_pow, ← mul_pow, ← em, ← sq_abs (p.s * n), en, sq_abs, mul_one]
    linarith only [col, p.cs.unit]
  have hdot : p.U * R 1 0 + p.V * R 1 1 = -(p.c * m) := by
    have t := hr.rows 2 1
    simp only [Fin.sum_univ_three,show (2 : Axis) ≠ 1 from by decide,↓reduceIte,h₀,h₁,h₂,em] at t
    apply mul_left_cancel₀ p.pos.ne'
    linarith only [t]
  have hperp : -p.D * m + p.L * n = 0 := by
    have t := hr.rows 0 1
    simp only [Fin.sum_univ_three,show (0 : Axis) ≠ 1 from by decide,↓reduceIte,h₃,h₅,h₆,em] at t
    unfold n
    linear_combination t - p.c * p.D * hdot + p.D * m * p.cs.unit
  obtain ⟨e, he, hf⟩ := perpendicular dl.unit mn hperp
  have hy₀ : R 1 0 = -(p.c * m * p.U) - n * p.V := by
    unfold n
    linear_combination p.U * hdot - R 1 0 * p.uv.unit
  have hy₁ : R 1 1 = -(p.c * m * p.V) + n * p.U := by
    unfold n
    linear_combination p.V * hdot - R 1 1 * p.uv.unit
  obtain ⟨a, b, c, d, f, g, t, u, v⟩ := r.rows
  refine ⟨r, e, p.pos, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change R 0 2 = r.x 0
      rw [a, h₃]; dsimp only [r]; ring
    · change R 0 0 = r.x 1
      rw [b, h₅]; dsimp only [r]; ring
    · change R 0 1 = r.x 2
      rw [c, h₆]; dsimp only [r]; ring
  · intro i
    fin_cases i
    · change R 1 2 = signOf e * r.y 0
      rw [d, em, he]; dsimp only [r]; ring
    · change R 1 0 = signOf e * r.y 1
      rw [f, hy₀, he, hf]; dsimp only [r]; ring
    · change R 1 1 = signOf e * r.y 2
      rw [g, hy₁, he, hf]; dsimp only [r]; ring
  · intro i
    fin_cases i
    · exact h₂.trans t.symm
    · exact h₀.trans u.symm
    · exact h₁.trans v.symm

end

end SquarePacking.CubePacking.Seventeen.Transverse
