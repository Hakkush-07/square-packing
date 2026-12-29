module

public import SquarePacking.Deficiency.WallSequence.Shortfall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing the finite jump price to the limiting slopes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling WallPrice
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

namespace Stable

variable {s : Stable p i A T K t u v} {k : ℕ} {a : Fin t} {y ρ θ : ℝ} {w : Fin t × ℝ → Fin n → ℝ}

local notation "↑ₑ" => ENNReal.ofReal

/-- Each strip pays for every jump up to an error negligible compared
to its physical length. The cutoff is fixed in the two inner limits. -/
theorem Fits.local_price (fit : s.Fits w) (f : Limits p i l b h) (pc : 0 < c) (pk : 0 < K)
    (d : Control p i) : s.Local d w := by
  filter_upwards [fit.approx] with y approx
  intro hy j xs window
  obtain ⟨F, pf, ready⟩ := f.ready pc K j
  refine ⟨fun a z => s.shortfall d w y j a z.1 z.2, ?_, ?_⟩
  · intro a
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε pe
    by_cases top : ε = ∞
    · exact Eventually.of_forall fun _ => by rw [top]; exact le_top
    have real := ENNReal.toReal_pos pe.ne' top
    obtain ⟨θ, pos, small, close⟩ := close_at real a j (approx (Ioo_subset_Icc_self hy) a)
    apply eventually_curry_iff.mpr
    filter_upwards [s.inside_region hy, close] with r inside near
    have limit := Price.eventually_small (fun k => (p k).positive) (f.scale_limit pc)
      (step_limit.comp f.grows) s.shrink (step_pos j) K F d.C (diskArea 200).toReal (step_pos r)
      small
    filter_upwards [ready, near, f.margins pc j (step_pos r), limit]
      with k test localFit space price
    have bound := shortfall_bound d fit pk pf test localFit (inside k a) space (window a)
    have pr := mul_pos (p k).radius_pos (step_pos r)
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr pr).ne' ENNReal.ofReal_ne_top).mpr
    apply (bound.trans (ENNReal.ofReal_le_ofReal price)).trans
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal top]
    exact le_rfl
  · exact Eventually.of_forall fun r => Eventually.of_forall fun k a =>
      (shortfall_le (s := s) (k := k) (a := a) (w := w) (y := y) d j r).mp le_rfl

end Stable

end SquarePacking.Deficiency.WallSequence
