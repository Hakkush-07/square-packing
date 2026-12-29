module

public import SquarePacking.Deficiency.WallSequence.Cuts
public import SquarePacking.Deficiency.WallAllocation.Four
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The four measured costs of one strictly compressed board -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

/-- All cutoffs through r share the same grids, work intervals and
time cuts. The error scale 1/(r+3) also controls the W17 exclusions. -/
structure Board (c : ℝ) where
  r : ℕ
  k : ℕ
  n : ℕ
  large : r ≤ k
  P : Packing (Fin n) k k
  strict : ∃ a : ℝ, 0 < a ∧ a < k ∧ ∀ i, (P.tile i).closedTile ⊆ rect a a
  E : ℝ
  scale : E = c * (k : ℝ) ^ (3 / 8 : ℝ)
  positive : 0 < E
  angle : E ^ (-1 / 12 : ℝ) ≤ slopeCutoffAngle
  slow : 1 / step r ≤ E ^ (1 / 24 : ℝ)
  waste : P.waste ≤ E
  w : ℝ → ℝ
  γ : ℝ
  weight : Weight w γ (step r)
  wide : 22 ≤ γ * E ^ (1 / 9 : ℝ)
  M : ℝ
  steep : 1 / step r ≤ M
  B : ℝ
  α : ℝ
  flat : 0 < α
  K : ℝ
  J : ℝ
  A : ℝ
  ρ : ℝ
  η : ℝ
  D : ℝ
  b : ℝ
  F : Flows P.pinwheelCompletion (E ^ (-1 / 12 : ℝ)) (left (E ^ (-1 / 3 : ℝ)))
  I : Finset ℤ
  I' : Finset ℤ
  V : ↥I → Tube P.pinwheelCompletion (E ^ (-1 / 12 : ℝ))
  H : ↥I' → Tube P.pinwheelCompletion (E ^ (-1 / 12 : ℝ))
  R : (↥I ⊕ ↥I') → Work
  vertical : Grid (F .vertical) (right k (E ^ (-1 / 3 : ℝ))) (E ^ (1 / 8 : ℝ))
    (E ^ (1 / 9 : ℝ)) 10 (E ^ (-1 / 3 : ℝ)) α (E ^ (-1 / 8 : ℝ)) K J A ρ (step r) D b γ I V
  horizontal : Grid (F .horizontal) (right k (E ^ (-1 / 3 : ℝ))) (E ^ (1 / 8 : ℝ))
    (E ^ (1 / 9 : ℝ)) 10 (E ^ (-1 / 3 : ℝ)) α (E ^ (-1 / 8 : ℝ)) K J A ρ (step r) D b γ I' H
  work : profiles (Sum.elim V H) R (left (E ^ (-1 / 3 : ℝ))) (right k (E ^ (-1 / 3 : ℝ)))
    K ρ η
  x : ℝ
  y : ℝ
  cutX : Cut .horizontal H (R ∘ Sum.inr) E (step r) x
  cutY : Cut .vertical V (R ∘ Sum.inl) E (step r) y
  price : Prices w γ α K D E r
  area : ∀ j ≤ r,
    let e := E ^ (-1 / 3 : ℝ)
    let U := E ^ (1 / 9 : ℝ)
    let h := step j ^ 4 / e ^ 2
    budget (Sum.elim V H) R (shortFamily F w U h B (step r) (e * U)) (left e) (right k e)
      (E ^ (1 / 8 : ℝ)) U h M (2 * (1 / step j ^ 2) * e) (E ^ (-5 / 6 : ℝ))
        (E ^ (-1 / 2 : ℝ)) E ≤ ENNReal.ofReal (4 + step r)

namespace Board

variable {c : ℝ} (p : Board c)

def lowCost (i : Fin 4) : ℝ≥0∞ :=
  let W := p.E ^ (1 / 8 : ℝ)
  let ν := p.E ^ (-5 / 6 : ℝ)
  let S := Iic ((p.k : ℝ) / 2)
  let f := low p.H (p.R ∘ Sum.inr) W ν (-5) (p.k + 5)
  let g := low p.V (p.R ∘ Sum.inl) W ν (-5) (p.k + 5)
  ![f S, f Sᶜ, g S, g Sᶜ] i / ENNReal.ofReal p.E

def midCost (i : Fin 4) : ℝ≥0∞ :=
  let W := p.E ^ (1 / 8 : ℝ)
  let ν := p.E ^ (-5 / 6 : ℝ)
  let μ := p.E ^ (-1 / 2 : ℝ)
  let f := middle p.V (p.R ∘ Sum.inl) W ν μ
  let g := middle p.H (p.R ∘ Sum.inr) W ν μ
  ![f (-5) p.y, f p.y (p.k + 5), g (-5) p.x, g p.x (p.k + 5)] i / ENNReal.ofReal p.E

def highCost (j : ℕ) : Fin 4 → ℝ≥0∞ :=
  let W := p.E ^ (1 / 8 : ℝ)
  let e := p.E ^ (-1 / 3 : ℝ)
  let U := p.E ^ (1 / 9 : ℝ)
  let μ := p.E ^ (-1 / 2 : ℝ)
  let S := Iic ((p.k : ℝ) / 2)
  let h := step j ^ 4 / e ^ 2
  let q := response (Sum.elim p.V p.H) (shortFamily p.F p.w U h p.B (step p.r) (e * U))
    (left e) (right p.k e) U p.M (2 * (1 / step j ^ 2) * e)
  let f := remainder p.H (p.R ∘ Sum.inr) W μ (-5) (p.k + 5) h p.E (q .vertical)
  let g := remainder p.V (p.R ∘ Sum.inl) W μ (-5) (p.k + 5) h p.E (q .horizontal)
  ![f S, f Sᶜ, g S, g Sᶜ]

/-- For all the tests in the prefix, only the high cost varies. -/
theorem total {j : ℕ} (hj : j ≤ p.r) :
    ∑ i, (2 * p.lowCost i + 2 * p.midCost i + p.highCost j i) ≤
      ENNReal.ofReal (4 + step p.r) := by
  let e := p.E ^ (-1 / 3 : ℝ)
  have span := (WallEndpoints.horizon (Nat.cast_nonneg p.k) e).2.2.2.2
  have full : (-10 : ℝ) ≤ p.k + 10 := by linarith [Nat.cast_nonneg (α := ℝ) p.k]
  have early := (span (left_mem_Icc.mpr full)).1
  have late := (span (right_mem_Icc.mpr full)).2
  have sub : Icc (0 : ℝ) p.k ⊆ Icc (-5 : ℝ) (p.k + 5) :=
    Icc_subset_Icc (by norm_num) (by linarith)
  have ps := step_pos j
  have pe := p.positive
  have ph : 0 < step j ^ 4 / e ^ 2 := by unfold e; positivity
  have ms : MeasurableSet (Iic ((p.k : ℝ) / 2)) := measurableSet_Iic
  exact (four_cost p.vertical p.horizontal p.work early late (sub p.cutX.interior)
    (sub p.cutY.interior) ph pe ms ms _ _ _ _ _).trans (p.area j hj)

end Board

end SquarePacking.Deficiency.WallSequence
