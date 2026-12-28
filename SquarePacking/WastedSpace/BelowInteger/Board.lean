module

public import SquarePacking.WastedSpace.BelowInteger.End
public import SquarePacking.WastedSpace.Staircase.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two tilted bands and four ends around an integer grid

The stacks need only fit in the band height. The price for rounding
the stack length is charged once per column.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

private theorem transpose {U V : Set Point} {b : ℝ}
    (h : Fits univ U b) (sub : ∀ p ∈ U, (p.2, p.1) ∈ V) : Fits univ V b := by
  obtain ⟨n,f,count,_,inside,sep,_⟩ := h
  let g (i : Fin n) : UnitSquare := ⟨((f i).center.2, (f i).center.1),-(f i).angle⟩
  have pull (i : Fin n) (p : Point) (hp : p ∈ (g i).openTile) :
      (p.2, p.1) ∈ (f i).openTile := by
    have eq : (f i).coord (p.2, p.1) = (((g i).coord p).2, ((g i).coord p).1) := by
      ext <;> simp only [g,UnitSquare.coord,Real.sin_neg,Real.cos_neg] <;> ring
    rw [UnitSquare.openTile,mem_preimage,eq]
    exact ⟨hp.2,hp.1⟩
  apply Fits.of_family g (by simpa using count) (fun _ => mem_univ _)
  · exact fun i p hp => sub _ (inside i (pull i p hp))
  exact fun i j p a b => by_contra fun h => disjoint_left.mp (sep h) (pull _ p a) (pull _ p b)

variable {z χ S L E : ℝ} {J N : ℕ}

private theorem tilted_stacks (hz : 0 < z) (fit : (N : ℝ) + z ≤ S * pitch z)
    (χ : ℝ) (J : ℕ) :
    Fits univ {p : Point | 0 < p.2 ∧ p.2 < S ∧ χ < p.1 - z * p.2 ∧
      p.1 - z * p.2 < χ + J * pitch z} (J * (N : ℝ)) := by
  let tile (v : Fin J × Fin N) := tilted z χ 0 v.1 v.2
  apply Fits.of_family tile (by simp) (fun _ => mem_univ _)
  · rintro ⟨i,j⟩ p h
    obtain ⟨l,r,b,t⟩ := column_bounds hz (Nat.zero_le _) j.isLt
      (show p ∈ (tilted z χ 0 i j).openTile from h)
    simp only [Nat.cast_zero,zero_mul,add_zero] at b t
    have ht := mul_le_mul_of_nonneg_right fit (a_pos z).le
    rw [mul_assoc,mul_a,mul_one] at ht
    have le : (i.val : ℝ) + 1 ≤ J := by exact_mod_cast i.isLt
    exact ⟨b,by linarith only [t,ht],
      by linarith only [l,mul_nonneg (Nat.cast_nonneg i.val) (pitch_pos z).le],
      r.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (pitch_pos _).le))⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ p hi hk
  obtain ⟨a,b⟩ := tilted_unique (J := fun _ => 0) (g := z) (s := χ)
    (i := i.val) (j := j.val) (k := k.val) (l := l.val) hi hk
  exact Prod.ext (Fin.ext a) (Fin.ext b)

/-- An end and its half turn fit on opposite sides of J tilted columns. -/
theorem band (hz : 0 < z) (fit : (N : ℝ) + z ≤ S * pitch z)
    (pχ : 0 ≤ χ) (split : L = 2 * χ + S * z + J * pitch z)
    (ends : Fits univ (trapezoid χ z S) (area χ z S - E)) :
    Fits univ (box L S) (L * S - J * (S * pitch z - N) - 2 * E) := by
  let X (p : Point) := p.1 - z * p.2
  let A := {p | p ∈ box L S ∧ X p < χ}
  let B := {p | p ∈ box L S ∧ X p < χ + J * pitch z}
  let C := {p | p ∈ box L S ∧ χ + J * pitch z < X p}
  have nn := mul_nonneg (Nat.cast_nonneg J) (pitch_pos z).le
  have left : Fits univ A (area χ z S - E) := by
    apply transpose ends
    rintro p ⟨x,u,y,v⟩
    exact ⟨⟨y,by linarith only [v,split,nn,pχ,mul_lt_mul_of_pos_left u hz],x,u⟩,
      by unfold X; dsimp; linarith only [v]⟩
  have right : Fits univ C (area χ z S - E) := by
    apply left.halfTurn L S
    rintro p ⟨⟨x,u,y,v⟩,h⟩
    change p.1 - z * p.2 < χ at h
    exact ⟨⟨sub_pos.mpr u,sub_lt_self _ x,sub_pos.mpr v,sub_lt_self _ y⟩,
      by unfold X; dsimp; linarith only [h,split]⟩
  have mid := tilted_stacks hz fit χ J
  have base : A ⊆ B := fun _ h => ⟨h.1,h.2.trans_le (le_add_of_nonneg_right nn)⟩
  have body := left.add mid base (by
    rintro p ⟨x,y,l,r⟩
    exact ⟨⟨by linarith only [l,pχ,mul_pos hz x],
      by linarith only [r,split,pχ,mul_lt_mul_of_pos_left y hz],x,y⟩,r⟩)
    (fun _ x y => x.2.not_ge y.2.2.1.le)
  apply (body.add right (fun _ h => h.1) (fun _ h => h.1)
    (fun _ a b => a.2.not_ge b.2.le)).lower
  unfold area
  linarith only [congrArg (fun r => r * S) split]

/-- Exact finite waste budget for an integer grid, two bands and four
trapezoids. Each band may use a different intercept and end loss. -/
theorem board {b J₁ J₂ : ℕ} {χ₁ χ₂ E₁ E₂ : ℝ}
    (hz : 0 < z) (ps : 0 ≤ S) (side : L = b + S) (fit : (N : ℝ) + z ≤ S * pitch z)
    (p₁ : 0 ≤ χ₁) (p₂ : 0 ≤ χ₂)
    (short : (b : ℝ) = 2 * χ₁ + S * z + J₁ * pitch z)
    (long : L = 2 * χ₂ + S * z + J₂ * pitch z)
    (ends₁ : Fits univ (trapezoid χ₁ z S) (area χ₁ z S - E₁))
    (ends₂ : Fits univ (trapezoid χ₂ z S) (area χ₂ z S - E₂)) :
    minimumWaste L ≤ (J₁ + (J₂ : ℝ)) * (S * pitch z - N) + 2 * (E₁ + E₂) := by
  have bot := band hz fit p₁ short ends₁
  have top := band hz fit p₂ long ends₂
  have grid := Fits.grid (A := univ) (mem_univ _) b b
  have all := (Staircase.Frame.assemble_square grid side ps bot top).forget
  have pl : 0 ≤ L := side.symm ▸ add_nonneg (Nat.cast_nonneg _) ps
  obtain ⟨n,P,count,_⟩ := all.toPacking
  apply (minimumWaste_le P pl).trans
  unfold Packing.waste
  rw [Fintype.card_fin]
  rw [side] at count ⊢
  linarith only [count]

end SquarePacking.WastedSpace.BelowInteger.Block
