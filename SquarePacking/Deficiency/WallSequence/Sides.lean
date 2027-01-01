module

public import SquarePacking.Deficiency.WallSequence.Limits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the same board from each wall -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

def direction : Fin 4 → TransportDirection := ![.horizontal, .horizontal, .vertical, .vertical]

def far : Fin 4 → Bool := ![false, true, false, true]

def half (k : ℝ) (f : Bool) := if f then (Iic (k / 2))ᶜ else Iic (k / 2)

def first (t : ℝ) (f : Bool) : ℝ := if f then t else -5

def last (k t : ℝ) (f : Bool) : ℝ := if f then k + 5 else t

namespace Board

variable {c : ℝ} (p : Board c)

def ids : TransportDirection → Finset ℤ
  | .vertical => p.I
  | .horizontal => p.I'

def tubes (d : TransportDirection) :
    ↥(p.ids d) → Tube p.P.pinwheelCompletion (p.E ^ (-1 / 12 : ℝ)) :=
  match d with
  | .vertical => p.V
  | .horizontal => p.H

def jobs (d : TransportDirection) : ↥(p.ids d) → Work :=
  match d with
  | .vertical => p.R ∘ Sum.inl
  | .horizontal => p.R ∘ Sum.inr

def time : TransportDirection → ℝ
  | .vertical => p.y
  | .horizontal => p.x

theorem grid (d : TransportDirection) :
    Grid (p.F d) (right p.k (p.E ^ (-1 / 3 : ℝ))) (p.E ^ (1 / 8 : ℝ))
      (p.E ^ (1 / 9 : ℝ)) 10 (p.E ^ (-1 / 3 : ℝ)) p.α (p.E ^ (-1 / 8 : ℝ))
      p.K p.J p.A p.ρ (step p.r) p.D p.b p.γ (p.ids d) (p.tubes d) := by
  cases d
  · exact p.vertical
  · exact p.horizontal

theorem data (d : TransportDirection) :
    profiles (p.tubes d) (p.jobs d) (left (p.E ^ (-1 / 3 : ℝ)))
      (right p.k (p.E ^ (-1 / 3 : ℝ))) p.K p.ρ p.η := by
  cases d
  · exact fun i => p.work (.inl i)
  · exact fun i => p.work (.inr i)

theorem cut (d : TransportDirection) :
    Cut p.height d (p.tubes d) (p.jobs d) p.E (step p.r) (p.time d) := by
  cases d
  · exact p.cutY
  · exact p.cutX

theorem span (d : TransportDirection) (i : ↥(p.ids d)) :
    Icc (-5 : ℝ) (p.k + 5) ⊆ Icc (p.jobs d i).first (p.jobs d i).last := by
  obtain ⟨a, z, _⟩ := p.data d i
  have hx := (WallEndpoints.horizon (Nat.cast_nonneg p.k) (p.E ^ (-1 / 3 : ℝ))).2.2.2.2
  have full : (-10 : ℝ) ≤ p.k + 10 := by linarith [Nat.cast_nonneg (α := ℝ) p.k]
  have early := (hx (left_mem_Icc.mpr full)).1
  have late := (hx (right_mem_Icc.mpr full)).2
  exact Icc_subset_Icc (by linarith [a.2]) (by linarith [z.1])

theorem low_eq (i : Fin 4) :
    let d := direction i
    p.lowCost i = low (p.tubes d) (p.jobs d) (p.E ^ (1 / 8 : ℝ)) (p.E ^ (-5 / 6 : ℝ))
      (-5) (p.k + 5) (half p.height (far i)) / ENNReal.ofReal p.E := by
  fin_cases i <;> rfl

theorem mid_eq (i : Fin 4) :
    let d := across (direction i)
    let t := p.time d
    p.midCost i = middle (p.tubes d) (p.jobs d) (p.E ^ (1 / 8 : ℝ)) (p.E ^ (-5 / 6 : ℝ))
      (p.E ^ (-1 / 2 : ℝ)) (first t (far i)) (last p.k t (far i)) / ENNReal.ofReal p.E := by
  fin_cases i <;> rfl

theorem high_eq (i : Fin 4) (j : ℕ) :
    let d := direction i
    let e := p.E ^ (-1 / 3 : ℝ)
    let U := p.E ^ (1 / 9 : ℝ)
    let h := step j ^ 4 / e ^ 2
    let q := response (Sum.elim p.V p.H) (shortFamily p.F p.w U h p.B (step p.r) (e * U))
      (left e) (right p.k e) U p.M (2 * (1 / step j ^ 2) * e)
    p.highCost j i = remainder (p.tubes d) (p.jobs d) (p.E ^ (1 / 8 : ℝ))
      (p.E ^ (-1 / 2 : ℝ)) (-5) (p.k + 5) h p.E (q (across d)) (half p.height (far i)) := by
  fin_cases i <;> rfl

end Board

end SquarePacking.Deficiency.WallSequence
