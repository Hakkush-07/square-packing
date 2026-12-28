module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TwoSpans
public import SquarePacking.WastedSpace.SharpWaste.Spans.Asymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction to span tests for one selected family per board

Only bounded-waste packings need a family. All four spans must
refer to the same two directions of the common budget.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {α : Type*} [Fintype α] {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (W μ : ℝ) (ν : α → Measure ℝ)

open Filter FourAngles Asymptotics

theorem finite_board {r s w E : ℝ} (hs : 0 < s) (nw : 0 ≤ w)
    (cost : six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * w + s))
    (two : ∀ d, BothSpans Q R long W μ ν d r s E) :
    ∃ Bv Bh Tv Th Nv Nh : ℝ, 0 ≤ Bv ∧ 0 ≤ Bh ∧
      Test r s Bv Th Nv ∧ Test r s Bh Tv Nh ∧
      Bv + Bh + Tv + Th + Nv + Nh ≤ 2 * w + s := by
  rw [six_eq] at cost
  simp only [← ENNReal.div_add_div_same] at cost
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  simp only [ENNReal.add_ne_top] at fin
  obtain ⟨⟨⟨⟨⟨fv,fh⟩,tv⟩,th⟩,nv⟩,nh⟩ := fin
  have col := two_spans Q R long W μ ν .vertical hs th nv (two _)
  have row := two_spans Q R long W μ ν .horizontal hs tv nh (two _)
  refine ⟨_,_,_,_,_,_,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,col,row,?_⟩
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top cost
  rw [ENNReal.toReal_ofReal (by positivity)] at b
  have f := ENNReal.add_ne_top.mpr ⟨fv,fh⟩
  have g := ENNReal.add_ne_top.mpr ⟨f,tv⟩
  have h := ENNReal.add_ne_top.mpr ⟨g,th⟩
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h,nv⟩) nh,ENNReal.toReal_add h nv,
    ENNReal.toReal_add g th,ENNReal.toReal_add f tv,ENNReal.toReal_add fv fh] at b
  exact b

/-- Keep the bound used to build the windows independent of the target
coefficient. The tests may refer to the angles of the actual packing. -/
structure Specification where
  bound : ℝ
  test : ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L) {ι : Type} [Fintype ι],
    (ι → Tube P.pinwheelCompletion δ) → (ι → Work) → (ι → Bool) → ℝ → ℝ →
    (ι → Measure ℝ) → TransportDirection → ℝ → ℝ → ℝ → Prop

def usual (r : ℝ) : Specification where
  bound := coefficientAt r
  test := by
    intro n L δ P ι i Q R long W μ ν d
    exact BothSpans Q R long W μ ν d

def SpanFamilies (r : ℝ) (spec : Specification := usual r)
    (boards : ℕ → ℝ := fun k => k + r) :=
  ∀ s > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    let L := boards k
    let E := L ^ (3 / 5 : ℝ)
    ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste / E ≤ spec.bound →
      ∃ (δ : ℝ) (α : Type) (_ : Fintype α) (Q : α → Tube P.pinwheelCompletion δ)
        (R : α → Work) (long : α → Bool) (W μ : ℝ) (ν : α → Measure ℝ),
        Parallel Q ∧ (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) ∧
        (∃ m ε K e, Selection Q R long L m ε W K e) ∧
        six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * (P.waste / E) + s) ∧
        ∀ d, spec.test P Q R long W μ ν d r s E

variable {r : ℝ}

theorem SpanFamilies.tests_on {boards : ℕ → ℝ} (f : SpanFamilies r (usual r) boards)
    (grow : Tendsto boards atTop atTop) : DirectionTests r boards := by
  intro s hs
  filter_upwards [f s hs,grow.eventually (eventually_ge_atTop 0)] with k b hl
  intro L E n P low
  obtain ⟨δ,α,inst,Q,R,long,W,μ,ν,_,_,_,cost,two⟩ := b P low
  exact finite_board Q R long W μ ν hs (div_nonneg (P.waste_nonneg hl hl)
    (Real.rpow_nonneg hl _)) cost two

theorem SpanFamilies.tests (f : SpanFamilies r) (hr : 0 < r) : DirectionTests r :=
  f.tests_on (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le)
    tendsto_natCast_atTop_atTop)

theorem SpanFamilies.asymptotic (f : SpanFamilies r) (hr : 0 < r) (hu : r < 1) :
    (fun k : ℕ => minimumWaste (k + r)) ~[atTop]
        (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) ∧
    (fun k : ℕ => orientationWaste 4 (k + r)) ~[atTop]
        (fun k => coefficientAt r * (k : ℝ) ^ (3 / 5 : ℝ)) :=
  (f.tests hr).asymptotic hr hu

end SquarePacking.WastedSpace.SharpWaste.Spans
