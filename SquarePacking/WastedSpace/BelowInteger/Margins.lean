module

public import SquarePacking.WastedSpace.BelowInteger.CutArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Filling the two margins of an end trapezoid

The left margin has a straight cut. A half turn makes the right margin
an increasing width. The two triangular tips above the panels are left
empty, with their areas included in the bounds.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

def trapezoid (χ z S : ℝ) : Set Point :=
  {p | 0 < p.1 ∧ p.1 < S ∧ 0 < p.2 ∧ p.2 < χ + z * p.1}

def wallCost (u Y V W : ℝ) := 114 * u ^ 2 + 228 * Y / u + u ^ 6 * V + W

def leftCost (u χ z R g : ℝ) :=
  wallCost u χ 0 (R + g * χ) + z * (R + g * χ) ^ 2 / (2 * d z g)

def rightCost (u χ z S s g V : ℝ) :=
  let Y := height χ z s g
  wallCost u Y V (S - s + V * Y) + z * (S - (s + g * Y)) ^ 2 / 2

variable {u z χ S R g s V H Y C : ℝ} {X : ℝ → ℝ}

theorem left_margin (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) (hχ : 0 ≤ χ)
    (large : 2 ^ 34 ≤ u) (lo : 1 ≤ u ^ 2 * g) (hi : u ^ 2 * g ≤ 2)
    (wide : 2 * u ^ 2 ≤ R) (room : R + g * χ ≤ S) :
    Fits univ {p | p ∈ trapezoid χ z S ∧ p.1 < R + g * p.2}
      (value χ z R g - leftCost u χ z R g) := by
  have pack := bent_wall (ι := Fin 0) (g := g) large hχ 0 0 (by simpa using lo)
    (by simpa using hi) (fun y => R + g * y) (by simpa using wide) (by simp)
  rw [left_area hz hd] at pack
  apply pack.mono
  · rintro p ⟨a,b,c,e⟩
    exact ⟨⟨a,by linarith only [b,room,mul_lt_mul_of_pos_left e hg],c,
      by linarith only [e,mul_pos hz a]⟩,b⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty]
  unfold leftCost wallCost
  linarith

theorem Profile.slope (h : Profile X s g H C V) {x y : ℝ} (le : x ≤ y) :
    (g - V) * (y - x) ≤ X y - X x ∧ X y - X x ≤ (g + V) * (y - x) := by
  obtain ⟨n,b,t,_,_,eq,cut⟩ := h
  have step (i) :
      |b i * max (t i - y) 0 - b i * max (t i - x) 0| ≤ |b i| * (y - x) := by
    rw [← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have bound : max (t i - x) 0 ≤ y - x + max (t i - y) 0 :=
      max_le (by linarith [le_max_left (t i - y) 0]) (by linarith [le_max_right (t i - y) 0])
    have lower := max_le_max (show t i - y ≤ t i - x by linarith) (le_refl (0 : ℝ))
    rw [abs_of_nonpos (sub_nonpos.mpr lower)]
    linarith
  have est := (Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (fun i => b i * max (t i - y) 0 - b i * max (t i - x) 0)).trans
      (Finset.sum_le_sum fun i _ => step i)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,eq] at est
  obtain ⟨a,b⟩ := abs_le.mp est
  constructor <;> linarith only [a,b,cut x,cut y]

private theorem reverse_wall (shape : Profile X s g Y C V)
    (large : 2 ^ 34 ≤ u) (py : 0 ≤ Y)
    (lo : 1 ≤ u ^ 2 * (g - V)) (hi : u ^ 2 * (g + V) ≤ 2)
    (wide : 2 * u ^ 2 ≤ S - (s + g * Y)) :
    Fits univ {p : Point | 0 < p.1 ∧ p.1 < S - X (Y - p.2) ∧ 0 < p.2 ∧ p.2 < Y}
      ((∫ y in (0 : ℝ)..Y, S - X (Y - y)) - wallCost u Y V (S - s + V * Y)) := by
  have endpt := shape.line (le_refl Y)
  have bound : S - X (Y - Y) ≤ S - s + V * Y := by
    rw [sub_self]
    linarith only [(shape.slope py).2,endpt]
  obtain ⟨n,b,t,_,_,v,cut⟩ := shape
  have sum : (∑ i, |-b i|) = V := by simpa using v
  have eq (y : ℝ) : S - X (Y - y) =
      S - X (Y - 0) + g * y + ∑ i, -b i * max (y - (Y - t i)) 0 := by
    rw [sub_zero,endpt,cut]
    simp_rw [neg_mul,show ∀ i, y - (Y - t i) = t i - (Y - y) from fun i => by ring,
      Finset.sum_neg_distrib]
    ring
  apply (bent_wall large py (fun i => -b i) (fun i => Y - t i) (g := g)
    (by rwa [sum]) (by rwa [sum]) (fun y => S - X (Y - y))
    (by rwa [sub_zero,endpt]) eq).lower
  rw [sum]
  unfold wallCost
  linarith only [bound]

theorem right_margin (shape : Profile X s g (height χ z s g) C V)
    (hz : 0 < z) (hd : 0 < d z g) (slack : 0 < d z (g + V))
    (py : 0 ≤ height χ z s g) (base : ∀ y ≥ 0, 0 ≤ X y)
    (large : 2 ^ 34 ≤ u) (lo : 1 ≤ u ^ 2 * (g - V)) (hi : u ^ 2 * (g + V) ≤ 2)
    (wide : 2 * u ^ 2 ≤ S - (s + g * height χ z s g)) :
    Fits univ {p | p ∈ trapezoid χ z S ∧ X p.2 < p.1}
      (area χ z S - (value χ z s g + C) - rightCost u χ z S s g V) := by
  let Y := height χ z s g
  have endpt := shape.line (le_refl Y)
  have roof : Y = χ + z * X Y := by rw [endpt]; exact crossing hd χ s
  have pack := reverse_wall shape large py lo hi wide
  rw [shape.right_area hz hd le_rfl] at pack
  refine (Fits.halfTurn pack S Y ?_).lower ?_
  · rintro p ⟨a,b,c,e⟩
    have q : 0 < Y - p.2 := sub_pos.mpr e
    have left : X (Y - p.2) < S - p.1 := by change p.1 < S - X (Y - p.2) at b; linarith
    refine ⟨⟨(base _ q.le).trans_lt left,sub_lt_self _ a,q,?_⟩,left⟩
    have rate := (shape.slope (show Y - p.2 ≤ Y by linarith)).2
    unfold d at slack
    linarith only [roof,mul_pos slack c,mul_le_mul_of_nonneg_left rate hz.le,
      mul_lt_mul_of_pos_left left hz]
  unfold rightCost
  linarith

end SquarePacking.WastedSpace.BelowInteger.Block
