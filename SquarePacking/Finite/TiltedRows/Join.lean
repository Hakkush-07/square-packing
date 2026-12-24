module

public import SquarePacking.Finite.TiltedRows.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extending and joining strips without changing orientations -/

@[expose] public section
noncomputable section

namespace SquarePacking.TiltedRows

open Set WastedSpace.Staircase

/-- A strip with gain e over its nominal b by q grid. -/
def Strip (A : Set ℝ) (b q : ℕ) (h e : ℝ) :=
  Fits A (box (b + h) (q + h)) (b * (q : ℝ) + e)

/-- Add upright rows at the end and use any spare width as padding. -/
theorem pad {A : Set ℝ} {b q r : ℕ} {h w e : ℝ}
    (zero : 0 ∈ A) (hh : 0 ≤ h) (le : w ≤ b + h) (qr : q ≤ r)
    (fit : Fits A (box w (q + h)) (b * (q : ℝ) + e)) : Strip A b r h e := by
  let U := box (b + h) (r + h)
  let V := {p ∈ U | (q : ℝ) + h < p.2}
  have cr : ((r - q : ℕ) : ℝ) = r - (q : ℝ) := Nat.cast_sub qr
  have extra : Fits A V (b * ((r - q : ℕ) : ℝ)) := by
    apply (Fits.grid zero b (r - q)).move 0 (q + h)
    rintro p ⟨x,x',y,y'⟩
    dsimp [V,U,box]
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) q]
  have both : Fits A U (b * (q : ℝ) + e + b * ((r - q : ℕ) : ℝ)) := by
    apply fit.add extra
    · rintro p ⟨x,x',y,y'⟩
      exact ⟨x,x'.trans_le le,y,y'.trans_le (by gcongr)⟩
    · exact fun _ g => g.1
    · exact fun _ g h => g.2.2.2.not_ge h.2.le
  rw [cr, show (b : ℝ) * q + e + b * (r - (q : ℝ)) = b * r + e by ring] at both
  exact both

/-- Put the second strip across the top with a quarter turn. The gap
between the two strip boxes is 1 - h. The filler grids are disjoint. -/
theorem join {A : Set ℝ} {b d q r k : ℕ} {h e f : ℝ} (zero : 0 ∈ A)
    (hp : 0 ≤ h) (hh : h ≤ 1) (xlen : b + 1 + r = k) (ylen : q + d = k)
    (left : Strip A b q h e) (right : Strip A d r h f) :
    Fits A (box (k + h) (k + h)) ((k : ℝ) ^ 2 + (e + f)) := by
  have xk : (b : ℝ) + 1 + r = k := by exact_mod_cast xlen
  have yk : (q : ℝ) + d = k := by exact_mod_cast ylen
  have bn := Nat.cast_nonneg (α := ℝ) b
  have rn := Nat.cast_nonneg (α := ℝ) r
  have qn := Nat.cast_nonneg (α := ℝ) q
  have dn := Nat.cast_nonneg (α := ℝ) d
  let U := box (k + h) (k + h)
  let V := {p ∈ U | (b : ℝ) + 1 < p.1 ∧ (q : ℝ) < p.2}
  let T := {p ∈ U | p.1 < (b : ℝ) + 1 ∧ (q : ℝ) + h < p.2}
  let D := {p ∈ U | (b : ℝ) + h < p.1 ∧ p.2 < q}
  have turned : Fits A V (d * (r : ℝ) + f) := by
    apply Fits.turn (U := box (d + h) (r + h)) _ (k + h) q
    · rintro p ⟨x,x',y,y'⟩
      dsimp [V,U,box]
      refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
    · apply Fits.halfTurn right (d + h) (r + h)
      rintro p ⟨x,x',y,y'⟩
      exact ⟨sub_pos.mpr x',sub_lt_self _ x,sub_pos.mpr y',sub_lt_self _ y⟩
  have top : Fits A T (((b : ℝ) + 1) * d) := by
    have grid := Fits.grid zero (b + 1) d
    push_cast at grid
    apply grid.move 0 (q + h)
    rintro p ⟨x,x',y,y'⟩
    dsimp [T,U,box]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
  have lower : Fits A D (((r : ℝ) + 1) * q) := by
    have grid := Fits.grid zero (r + 1) q
    push_cast at grid
    apply grid.move (b + h) 0
    rintro p ⟨x,x',y,y'⟩
    dsimp [D,U,box]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
  unfold Strip at left
  have pair := left.add turned (subset_union_left (t := V)) subset_union_right (by
    rintro p ⟨_,x,_,_⟩ ⟨_,x',_⟩
    linarith)
  have filler := top.add lower (subset_union_left (t := D)) subset_union_right (by
    rintro p ⟨_,_,y⟩ ⟨_,_,y'⟩
    linarith)
  have all := pair.add (T := U) filler (by
    rintro p (⟨x,x',y,y'⟩ | g)
    · exact ⟨x,by linarith,y,by linarith⟩
    · exact g.1) (by rintro p (g | g) <;> exact g.1) (by
    rintro p (⟨_,x,_,y⟩ | ⟨_,x,y⟩) (⟨_,x',y'⟩ | ⟨_,x',y'⟩) <;> linarith)
  exact all.lower (le_of_eq (by
    have area : ((b : ℝ) + 1 + r) * (q + d) = (k : ℝ) ^ 2 := by rw [xk, yk, sq]
    rw [← area]
    ring))

end SquarePacking.TiltedRows
