module

public import SquarePacking.WastedSpace.BelowInteger.Margins
public import SquarePacking.WastedSpace.BelowInteger.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A complete trapezoid at the end of a band -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

variable {u z χ S R g₀ s g V C E : ℝ} {X : ℝ → ℝ} {B M P : ℕ}

private theorem assemble (shape : Profile X s g (height χ z s g) C V)
    (above : ∀ y, R + g₀ * y ≤ X y)
    (body : Fits univ (region χ z (fun y => R + g₀ * y) X)
      (value χ z s g + C - value χ z R g₀ - E))
    (hz : 0 < z) (hχ : 0 ≤ χ) (hd : 0 < d z g) (slack : 0 < d z (g + V))
    (py : 0 ≤ height χ z s g) (lower : g - V ≤ g₀) (upper : g₀ ≤ g + V)
    (large : 2 ^ 34 ≤ u) (lo : 1 ≤ u ^ 2 * (g - V)) (hi : u ^ 2 * (g + V) ≤ 2)
    (wide : 2 * u ^ 2 ≤ R) (room : 2 * u ^ 2 ≤ S - (s + g * height χ z s g)) :
    Fits univ (trapezoid χ z S)
      (area χ z S - (E + leftCost u χ z R g₀ + rightCost u χ z S s g V)) := by
  let Y := height χ z s g
  have endpt := shape.line (le_refl Y)
  have pg := pos_of_mul_pos_right (zero_lt_one.trans_le lo) (sq_nonneg u)
  have pg₀ := pg.trans_le lower
  have nn : 0 ≤ 2 * u ^ 2 := by positivity
  have pr := nn.trans wide
  have base (y : ℝ) (hy : 0 ≤ y) := (add_nonneg pr (mul_nonneg pg₀.le hy)).trans (above y)
  have roof : Y = χ + z * X Y := by rw [endpt]; exact crossing hd χ s
  have tall : χ ≤ Y := by linarith only [roof,mul_nonneg hz.le (base Y py)]
  have inside : X Y ≤ S := by rw [endpt]; linarith only [room,nn]
  have first : R + g₀ * χ ≤ S :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left tall pg₀.le)).trans ((above Y).trans inside)
  have hd₀ : 0 < d z g₀ := by
    unfold d at slack ⊢
    linarith only [slack,mul_le_mul_of_nonneg_left upper hz.le]
  have left := left_margin hz pg₀ hd₀ hχ large
    (lo.trans (mul_le_mul_of_nonneg_left lower (sq_nonneg u)))
    ((mul_le_mul_of_nonneg_left upper (sq_nonneg u)).trans hi) wide first
  have right := right_margin shape hz hd slack py base large lo hi room
  let U := {p : Point | p ∈ trapezoid χ z S ∧ p.1 < X p.2}
  have sub : region χ z (fun y => R + g₀ * y) X ⊆ U := by
    rintro p ⟨a,b,c,e⟩
    have low : p.2 ≤ Y := by
      by_contra! high
      have t := shape.line high.le
      rw [t] at e
      have ht := (div_lt_iff₀ hd).mp high
      unfold d at ht
      linarith only [ht,b,mul_lt_mul_of_pos_left e hz]
    have bound : X p.2 ≤ X Y := by
      linarith only [(shape.slope low).1,mul_nonneg pg.le (sub_nonneg.mpr low)]
    exact ⟨⟨(add_nonneg pr (mul_nonneg pg₀.le a.le)).trans_lt c,
      e.trans_le (bound.trans inside),a,b⟩,e⟩
  have whole := left.add (T := U) body (fun p h => ⟨h.1,h.2.trans_le (above p.2)⟩) sub
    (fun _ a b => a.2.not_ge b.2.2.1.le)
  apply (whole.add right (fun _ h => h.1) (fun _ h => h.1)
    (fun _ a b => a.2.not_ge b.2.le)).lower
  linarith

/-- A finite end packing. The only inputs from the chain are its initial
line, final line, next start and total loss. The slope and width tests
allow the same panel scale u on both sides. -/
theorem Run.finish (h : Run χ z R g₀ s g B E)
    (hz : 0 < z) (hχ : 0 ≤ χ) (hg : 0 < g) (hd : 0 < d z g)
    (roof : required z g M B ≤ χ + z * s) (short : (B : ℝ) + duration z g P ≤ M)
    (large : 2 ^ 34 ≤ u) (wide : 2 * u ^ 2 ≤ R) :
    let t := stop s z g P
    let V := g - g₀ + 2 * κ z g
    0 < d z (g + V) → 1 ≤ u ^ 2 * (g - V) → u ^ 2 * (g + V) ≤ 2 →
    2 * u ^ 2 ≤ S - (t + g * height χ z t g) →
    Fits univ (trapezoid χ z S)
      (area χ z S - (E + lastLoss χ z s g M B P +
        leftCost u χ z R g₀ + rightCost u χ z S t g V)) := by
  intro t V slack lo hi room
  obtain ⟨X,C,shape,above,body⟩ := h.last hz hg hd roof short
  have py := (add_nonneg (Nat.cast_nonneg B)
    (div_nonneg (Nat.cast_nonneg P) (Z_pos hz hg hd).le)).trans (stop_height hz hg hd roof short)
  have change : 0 ≤ g - g₀ := by
    obtain ⟨_,_,_,⟨_,_,_,_,_,eq,_⟩,_⟩ := h
    rw [← eq]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk := bend_pos hz hg hd
  exact assemble shape above body hz hχ hd slack py (by linarith) (by linarith)
    large lo hi wide room

end SquarePacking.WastedSpace.BelowInteger.Block
