module

public import SquarePacking.Deficiency.WallSequence.Profiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The paid inequality on the limiting profiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

def stripMeasure (t : ℕ) := (Measure.count : Measure (Fin t)).prod (volume : Measure ℝ)

namespace Stable

variable (s : Stable p i A T K t u v) {w : Fin t × ℝ → Fin n → ℝ}

def cost (j : ℕ) : Fin n → ℝ :=
  captured ((p j).field i) (p j).radius (s.sample j).G ∘ (s.labels j).x

theorem paid (j : ℕ) : A * (2 * (m / (m + 1 : ℝ)) -
    mean m (fun a => value (s.cost j) (extend u a)) -
    mean m (fun a => value (s.cost j) (extend v a))) ≤ T := by
  unfold cost
  rw [(s.labels j).mean_eq (s.labels j).left, (s.labels j).mean_eq (s.labels j).right]
  exact (s.sample j).paid

variable {s}

theorem Fits.integrable (f : s.Fits w) (x : Fin n) :
    Integrable (fun z => w z x ^ 2) (stripMeasure t) :=
  (strip_integral (f.meas x) (fun z => f.size z x) (fun z hz => f.outside z hz x)).1

theorem Fits.cost_limit (f : s.Fits w) (x : Fin n) :
    Tendsto (fun j => s.cost j x) atTop (𝓝 (energy (stripMeasure t) w x)) := by
  refine energy_limit (F := fun j => (s.sample j).G) (d := fun j => (p j).d)
    (x := fun j => (s.labels j).x x) (fun j => (p j).radius_pos)
    (fun j => exact_scale (p j).positive) (fun j => (s.labels j).cells)
    (fun j => (p j).field_continuous i) (f.meas x) (fun z => f.size z x)
    (fun z hz => f.outside z hz x) ?_ ?_
  · intro j a y
    obtain ⟨_, _, _, col⟩ := (s.tested j x).1
    have nn (z : ℝ) : 0 ≤ (p j).field i ((s.labels j).x x, z) := norm_nonneg _
    rw [abs_div, abs_of_nonneg (nn _), abs_of_pos (p j).d_pos, div_le_iff₀ (p j).d_pos]
    exact col.bound _
  · intro a
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    have lim := (f.pointwise a x y hy).abs
    refine lim.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    unfold slope base
    rw [s.exact_trace, abs_div, abs_of_pos (p j).d_pos, abs_div, abs_abs,
      abs_of_pos (p j).d_pos]

theorem Fits.value_limit (f : s.Fits w) (x : Option (Fin n)) :
    Tendsto (fun j => value (s.cost j) x) atTop
      (𝓝 (value (energy (stripMeasure t) w) x)) := by
  cases x
  · exact tendsto_const_nhds
  · exact f.cost_limit _

theorem Fits.paid_limit (f : s.Fits w) :
    let g := energy (stripMeasure t) w
    A * (2 * (m / (m + 1 : ℝ)) - mean m (fun a => value g (extend u a)) -
      mean m (fun a => value g (extend v a))) ≤ T := by
  intro g
  have limit (l : Fin m → Option (Fin n)) :
      Tendsto (fun j => mean m (fun a => value (s.cost j) (extend l a))) atTop
        (𝓝 (mean m fun a => value g (extend l a))) :=
    (tendsto_finsetSum _ fun a _ => f.value_limit (extend l a)).div_const _
  exact le_of_tendsto ((((tendsto_const_nhds (x := 2 * (m / (m + 1 : ℝ)))).sub
    (limit u)).sub (limit v)).const_mul A) (Eventually.of_forall s.paid)

end Stable

end SquarePacking.Deficiency.WallSequence
