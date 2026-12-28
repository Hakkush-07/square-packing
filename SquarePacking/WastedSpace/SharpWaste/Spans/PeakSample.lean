module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CellValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A peak bound on the second trajectory

Use the upper bound from variation itself in the peak penalty.
It dominates the whole interpolant and only depends on the
entering cell, so no measurable choice of maximizer is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    {R : ↥f.grid → Work} {μ : ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)

def peakBill (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : ↥f.grid → Work) (μ l b : ℝ) (i : ↥f.grid) :=
  peakAdd (f.large i) (R i) μ l b

def partnerLabel (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (u : ℝ → ℝ) (y p : ℝ) (right : Bool) (z : ℝ) :=
  f.flow.label (second d u right p z,y)

def peakAt (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : ↥f.grid → Work) (μ : ℝ) (u : ℝ → ℝ) (y p : ℝ) (right : Bool) (z : ℝ) :=
  let l := min y (remote L right)
  let v := max y (remote L right)
  μ + cellValue W (fun i _ => peakBill f R μ l v i) (partnerLabel f u y p right z)

def profileAt (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : ↥f.grid → Work) (u : ℝ → ℝ) (y p : ℝ) (right : Bool) (z t : ℝ) :=
  cellValue W (fun i _ => uncut (f.large i) (R i) t) (partnerLabel f u y p right z)

theorem peakBill_nn (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : ↥f.grid → Work) (μ l v : ℝ) (i : ↥f.grid) : 0 ≤ peakBill f R μ l v i :=
  peak_add_nonneg (f.retained.tube i).scaled.toBasic _ _ _ _

theorem peakAt_nn (pm : 0 ≤ μ) (right : Bool) (z : ℝ) :
    0 ≤ peakAt f R μ u y p right z :=
  add_nonneg pm (cell_nonneg (fun i _ => peakBill_nn f R _ _ _ i) _)

namespace ComparisonLine

include c

theorem partner_cell (right : Bool) {z : ℝ} (hz : z ∈ G) :
    ∃ i : ↥f.grid, partnerLabel f u y p right z ∈ labels W i :=
  (c.paths.members hz ((c.launch right).step z hz)).2

theorem remote_cap (pm : 0 ≤ μ) (right : Bool) (i : ↥f.grid) :
    (f.large i).clipped (R i) (remote L right) ≤ μ := by
  have out : remote L right ≤ -2 ∨ L + 2 ≤ remote L right := by
    cases right <;> norm_num [remote]
  have hs : δ ≤ Real.pi / 8 := by
    have h := c.small
    unfold slopeCutoffAngle at h
    linarith [Real.pi_pos]
  have basic := (f.retained.tube i).scaled.toBasic
  rw [Tube.clipped,Tube.patched_zero (c.inner.1.trans c.inner.2) c.pos hs out,
    (f.retained.tube i).slope,sub_zero,abs_zero,cut,
    max_eq_right (sub_nonpos.mpr (div_nonneg basic.floor basic.weight.pos.le))]
  exact pm

theorem profile_peak (right : Bool) (pw : 0 < W) (pm : 0 ≤ μ)
    (cap : ∀ i, (f.large i).clipped (R i) y ≤ μ)
    (fin : ∀ i, peakVariation (f.large i) (R i) μ
      (min y (remote L right)) (max y (remote L right)) ≠ ∞)
    {z t : ℝ} (hz : z ∈ G) (ht : t ∈ spanInterval L y right) :
    profileAt f R u y p right z t ≤ peakAt f R μ u y p right z := by
  obtain ⟨i,hi⟩ := c.partner_cell right hz
  dsimp only [profileAt,peakAt]
  rw [cell_eval pw _ hi,cell_eval pw _ hi]
  apply peak_add ht _ _ (fin i)
  · rcases min_choice y (remote L right) with a|a <;> rw [a]
    · exact cap _
    exact c.remote_cap pm _ _
  rcases max_choice y (remote L right) with a|a <;> rw [a]
  · exact cap _
  exact c.remote_cap pm _ _

end ComparisonLine

end SquarePacking.WastedSpace.SharpWaste.Spans
