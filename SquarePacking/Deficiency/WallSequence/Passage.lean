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

/-- Once the costs have converged, only ordered passages along the selected
wall are needed. The variation estimate still uses both families of profiles. -/
theorem Limits.mesh (f : Limits p i l b h) (pc : 0 < c)
    (tests : HasPassages p (direction i)) {ξ : ℝ} (pa : 0 < A) (px : 0 < ξ) (m : ℕ) :
    c ^ (-(8 / 3 : ℝ)) * A * (2 * (m / (m + 1 : ℝ)) -
      A * Real.sqrt A * OpenList.coefficient * (liminf h atTop).toReal /
        (8 * Real.sqrt 8)) ≤ l.toReal * b.toReal / 2 + ξ := by
  obtain ⟨K, pk, t, n, u, v, k, later, ⟨s⟩⟩ := f.stable pc tests pa px m
  obtain ⟨j, grow, w, fit⟩ := s.profiles pk
  have sub := (f.subseq later).subseq grow
  obtain ⟨control⟩ := variation ((p ∘ k) ∘ j) i
  have test := fit.local_price sub pc pk control
  apply fit.mesh pc pa sub test
  rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos pc _).ne']

/-- On a board shortened in width, the bottom (0) and top (1) each
satisfy the cap inequalities with their original limiting costs. -/
theorem Limits.horizontal_tests (f : Limits p i l b h) (pc : 0 < c)
    (width : ∀ n, (p n).original.StrictlyCompressed) (wall : i = 0 ∨ i = 1) :
    Wall.Tests l.toReal b.toReal (liminf h atTop).toReal (c ^ (-(8 / 3 : ℝ))) := by
  have rows : HasPassages p (direction i) := by
    rw [show direction i = .horizontal by rcases wall with rfl | rfl <;> rfl]
    exact f.horizontal_passages pc width
  intro A pa
  exact Sampling.wall_inequality fun _ px => Eventually.of_forall (f.mesh pc rows pa px)

end SquarePacking.Deficiency.WallSequence
