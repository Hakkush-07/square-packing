module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Tree

/-! # Exact coefficient comparison for the oblique patch

Three exponents index a monomial. Combining equal powers at each operation
keeps products small even when expanding all 135 Bernstein basis elements.
Only the soundness of a successful cancellation is needed.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

namespace Poly

section
variable (x y z : ℝ)

noncomputable def mono (m : Powers) : ℝ := x^m.1 * y^m.2.1 * z^m.2.2

noncomputable def interpret : Terms → ℝ
  | [] => 0
  | (m,c)::ts => c * mono x y z m + interpret ts

noncomputable def value (p : Poly) := interpret x y z p.terms

private theorem eval_insert (m : Powers) (c : ℤ) (ts : Terms) :
    interpret x y z (insertTerm m c ts) = c * mono x y z m + interpret x y z ts := by
  induction ts with
  | nil =>
    by_cases h : c = 0 <;> simp [insertTerm, h, interpret]
  | cons a ts ih =>
    obtain ⟨n,d⟩ := a
    rw [insertTerm]
    split
    · subst n
      split
      · rename_i h
        rw [interpret, ← add_assoc, ← add_mul, ← Int.cast_add, h]
        simp
      · rw [interpret, interpret, Int.cast_add]
        ring
    · rw [interpret, ih, interpret]
      ring

private theorem eval_add (p q : Terms) :
    interpret x y z (addTerms p q) = interpret x y z p + interpret x y z q := by
  induction p with
  | nil => simp [interpret, addTerms]
  | cons a p ih =>
    obtain ⟨m,c⟩ := a
    rw [addTerms, eval_insert, ih, interpret, add_assoc]

private theorem eval_scale (m : Powers) (c : ℤ) (q : Terms) :
    interpret x y z (scaleTerms m c q) = c * mono x y z m * interpret x y z q := by
  induction q with
  | nil => simp [interpret, scaleTerms]
  | cons a q ih =>
    obtain ⟨n,d⟩ := a
    rw [scaleTerms, interpret, ih, interpret]
    simp only [mono, pow_add, Int.cast_mul]
    ring

private theorem eval_mul (p q : Terms) :
    interpret x y z (mulTerms p q) = interpret x y z p * interpret x y z q := by
  induction p with
  | nil => simp [interpret, mulTerms]
  | cons a p ih =>
    obtain ⟨m,c⟩ := a
    rw [mulTerms, eval_add, eval_scale, ih, interpret, add_mul]

@[simp] theorem value_const (n : ℤ) : value x y z (const n) = n := by
  simp [value, const, eval_insert, mono, interpret]

@[simp] theorem value_nat (n : ℕ) :
    value x y z (OfNat.ofNat n) = (n : ℝ) := by
  change value x y z (const (n : ℤ)) = _
  rw [value_const, Int.cast_natCast]

@[simp] theorem value_zero : value x y z 0 = 0 := by
  rw [value_nat, Nat.cast_zero]

@[simp] theorem value_one : value x y z 1 = 1 := by
  rw [value_nat, Nat.cast_one]

@[simp] theorem value_X : value x y z X = x := by simp [value, X, interpret, mono]
@[simp] theorem value_Y : value x y z Y = y := by simp [value, Y, interpret, mono]
@[simp] theorem value_Z : value x y z Z = z := by simp [value, Z, interpret, mono]

@[simp] theorem value_add (p q : Poly) :
    value x y z (p + q) = value x y z p + value x y z q := eval_add x y z p.terms q.terms

@[simp] theorem value_mul (p q : Poly) :
    value x y z (p * q) = value x y z p * value x y z q := eval_mul x y z p.terms q.terms

@[simp] theorem value_neg (p : Poly) : value x y z (-p) = -value x y z p := by
  change value x y z (const (-1) * p) = _
  simp

@[simp] theorem value_sub (p q : Poly) :
    value x y z (p - q) = value x y z p - value x y z q := by
  change value x y z (p + -q) = _
  simp [sub_eq_add_neg]

@[simp] theorem value_pow (p : Poly) (n : ℕ) :
    value x y z (p ^ n) = value x y z p ^ n := by
  induction n with
  | zero => change value x y z 1 = _; simp
  | succ n ih =>
    change value x y z (p ^ n * p) = _
    rw [value_mul, ih, pow_succ]

private theorem value_collect {n : ℕ} (f : Fin n → Poly) :
    value x y z (collect f) = ∑ i, value x y z (f i) := by
  induction n with
  | zero => simp [collect]
  | succ n ih => rw [collect, Fin.sum_univ_succ, value_add, ih]

theorem value_expand (t : Table) : value x y z (expand t) = eval t x y z := by
  simp [expand, value_collect, basisPoly, eval, basis]

theorem matchesTable_sound {p q : Poly} (h : matchesTable p q = true) :
    value x y z p = value x y z q := by
  have ht : (p - q).terms = [] := List.isEmpty_iff.mp h
  have hz : value x y z (p - q) = 0 := by rw [value, ht, interpret]
  exact sub_eq_zero.mp ((value_sub x y z p q).symm.trans hz)

end

end Poly
end SquarePacking.CubePacking.Seventeen.Patch.Oblique
