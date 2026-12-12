module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Sound

/-! # Excluding two chord violations with the same transverse offset -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

def Branch.index (d : Branch) : Axis := if d.first then 1 else 2

variable (r : Rotation)

def gap (b : Bool) : ℝ :=
  let f := if b then r.W else r.U
  (r.c + r.s * f) / 2 - r.c * r.s * f

def distance (d : Branch) (a : ℝ) := signOf (!d.neg) * a - bit d.inner / 5

def far (d : Branch) (a y : ℝ) :=
  r.B * distance d a + r.A * ((207 - 157 * bit d.base) / 500 - bit (!d.base) * y) - r.gap

def near (d : Branch) (a y : ℝ) :=
  signOf d.pos * (r.y d.index * distance d a - r.x d.index * y) - gap r d.first

def wall (a p : ℝ) := 9 / 5 - 2 * a - (r.x 0 - r.x 1 + p)

set_option maxHeartbeats 1800000 in
-- Evaluate the affine form on the three unit circles.
theorem form_eq (d : Branch) (m : Mix) (a y : ℝ) :
    eval (form d m r.first r.second ⟨r.c,r.s,r.c*r.s,1⟩) (500*a) (500*y) 0 =
      500 * ((m.chord + bit d.base * m.face) * far r d a y +
        bit (!d.base) * m.face * near r d a y +
        bit (!d.inner) * m.left * wall r a (r.x 2) +
        bit (!d.inner) * m.right * wall r a (-(r.x 2))) := by
  unfold far near distance wall gap Rotation.gap Rotation.x Rotation.y eval form Branch.index
  simp only [Rotation.first, Rotation.second, Rotation.third, unit, X, Y]
  ring

theorem exclude {d : Branch} {u y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (2 / 5))
    (hy : y ∈ Set.Icc (0 : ℝ) (207 / 500))
    (hw : d.inner = false → u ≤ 9 / 10 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2)
    (cert : ∃ t, check d t root) (hf : 0 < far r d u y)
    (hs : d.base = false → 0 < near r d u y) : False := by
  obtain ⟨t, ht⟩ := cert
  obtain ⟨a, ha, _, hA, hB⟩ := r.ab.parameter
  obtain ⟨b, hb, _, hU, hW⟩ := r.uw.parameter
  obtain ⟨g, hg, _, hc', hs'⟩ := r.cs.parameter
  have rootmem : root.has a b g := by
    have hit {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : Range.Contains ⟨0, scale⟩ x := by
      norm_num [Range.Contains, scale]
      constructor <;> linarith [h.1, h.2]
    exact ⟨hit ha, hit hb, hit hg⟩
  obtain ⟨m, hp, he⟩ := sound t ht rootmem ⟨hA, hB, hU, hW, hc', hs'⟩
    (u := 500 * u) (y := 500 * y) (by constructor <;> linarith [hu.1,hu.2])
    (by constructor <;> linarith [hy.1,hy.2])
  change eval (form d m r.first r.second ⟨r.c,r.s,r.c*r.s,1⟩) _ _ _ ≤ _ at he
  rw [form_eq] at he
  have pos : 0 < (m.chord + bit d.base * m.face) * far r d u y +
      bit (!d.base) * m.face * near r d u y := by
    cases hh : d.base
    · have hn := hs hh
      simp only [bit, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, Bool.not_false, one_mul]
      rcases Nat.eq_zero_or_pos m.chord with h₁ | h₁
      · have h₂ : 0 < m.face := by omega
        rw [h₁, Nat.cast_zero, zero_mul, zero_add]
        positivity
      · positivity
    · have hm : (0 : ℝ) < m.chord + (m.face : ℝ) := by exact_mod_cast hp
      simpa [bit] using mul_pos hm hf
  have aux (n : ℕ) (x : ℝ) (hx : x ≤ |r.x 2|) :
      0 ≤ bit (!d.inner) * n * wall r u x := by
    cases hh : d.inner
    · simp only [bit, Bool.not_false, ↓reduceIte, one_mul]
      apply mul_nonneg (by positivity)
      unfold wall
      linarith only [hw hh, hx, le_abs_self (r.x 0), neg_le_abs (r.x 1)]
    · simp [bit]
  linarith only [he, pos, aux m.left _ (le_abs_self _), aux m.right _ (neg_le_abs _)]

end

end SquarePacking.CubePacking.Seventeen.FaceTest
