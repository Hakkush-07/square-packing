module

public import SquarePacking.WastedSpace.Staircase.Ends
import Mathlib.Tactic.Linarith

/-! # Joining a layer to the remaining wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- The part above the current cut in translated coordinates. -/
def remaining (t W H : ℝ) (F : ℝ → ℝ) : Set Point :=
  {z | 0 < z.1 ∧ z.1 - t * z.2 < W ∧ F z.1 < z.2 ∧ z.2 < H}

/-- Advance one layer. Far from the origin the two extended lines may
cross, but then the sloping wall itself ensures containment. -/
theorem advance {A : Set ℝ} {t W H d n q : ℝ} {F G F' : ℝ → ℝ}
    (zero : 0 ∈ A) (tp : 0 < t) (wide : 1 ≤ W) (dp : 0 ≤ d) (tall : d ≤ H)
    (order : ∀ x, 0 < x → F x ≤ G x ∨ W ≤ x - t * F x)
    (strip : ∀ x ∈ Ioo 0 1, G x ≤ d)
    (join : ∀ x, 0 < x → G (1 + x) ≤ d + F' x)
    (layer : Fits A {z | z ∈ remaining t W H F ∧ z.2 < G z.1} n)
    (tail : Fits A (remaining t (W - 1 + t * d) (H - d) F') q) :
    Fits A (remaining t W H F) (n + (H - d - 1) + q) := by
  let R := remaining t W H F
  let C := {z : Point | z ∈ R ∧ G z.1 < z.2 ∧ z.1 < 1}
  let B := {z : Point | z ∈ R ∧ (z.2 < G z.1 ∨ z.1 < 1)}
  let T := {z : Point | z ∈ R ∧ G z.1 < z.2 ∧ 1 < z.1}
  have above (x y : ℝ) (xp : 0 < x) (right : x - t * y < W) (cut : G x < y) :
      F x < y := by
    rcases order x xp with h | h
    · exact h.trans_lt cut
    · exact lt_of_mul_lt_mul_left (by linarith : t * F x < t * y) tp.le
  have col : Fits A C (H - d - 1) := by
    have base : Fits A (box 1 (H - d)) (H - d - 1) := by
      simpa using Fits.columns zero 1 (sub_nonneg.mpr tall)
    apply base.move 0 d
    rintro z ⟨xp, xu, yp, yu⟩
    have right : z.1 - t * (d + z.2) < W := by
      linarith [mul_pos tp (add_pos_of_nonneg_of_pos dp yp)]
    have cut := (strip z.1 ⟨xp, xu⟩).trans_lt (lt_add_of_pos_right d yp)
    simp only [C, mem_ofPred_eq, zero_add]
    exact ⟨⟨xp, right, above _ _ xp right cut, by linarith⟩, cut, xu⟩
  have future : Fits A T q := by
    apply tail.move 1 d
    rintro z ⟨xp, xu, yp, yu⟩
    have right : 1 + z.1 - t * (d + z.2) < W := by linarith
    have cut := (join z.1 xp).trans_lt (by linarith : d + F' z.1 < d + z.2)
    have pos : 0 < 1 + z.1 := by linarith
    exact ⟨⟨pos, right, above _ _ pos right cut, by linarith⟩, cut, by linarith⟩
  have first := layer.add (T := B) col
    (fun _ h => ⟨h.1, Or.inl h.2⟩) (fun _ h => ⟨h.1, Or.inr h.2.2⟩)
    (fun _ h k => (not_lt_of_ge h.2.le) k.2.1)
  apply first.add future (fun _ h => h.1) (fun _ h => h.1)
  intro z l r
  exact l.2.elim (fun h => (not_lt_of_ge h.le) r.2.1)
    (fun h => (not_lt_of_ge h.le) r.2.2)

/-- The gap after the horizontal shift has the required sign, including
at a kink and where the profile becomes constant. -/
theorem reset_join (s M t x : ℝ) (V : ℝ → ℝ) (mono : Monotone V) (ht : 0 ≤ t) :
    M + s * (1 + x) - V (t * (1 + x)) ≤ M + s + (s * x - V (t * x)) := by
  linarith only [mono (show t * x ≤ t * (1 + x) by linarith)]

end SquarePacking.WastedSpace.FourAngles
