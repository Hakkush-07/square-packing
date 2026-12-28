module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SampledRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Discrete variation on every sufficiently large near-sharp board -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint FourAngles

variable {r H ε ρ : ℝ} {g d : ℕ}

/-- The block fraction is g/d and the observation fraction is 1/d.
Increasing the stride refines only the auxiliary clock. The board limit
comes last, so the mesh never depends on the size of the board. -/
theorem sampled_runs (hr : 0 < r) (hu : r < 1) (ph : 0 ≤ H) (pe : 0 < ε)
    (pg : 0 < g) (pd : 0 < d) (fine : 1 / (d : ℝ) ≤ ρ)
    (small : ρ ≤ 1 / 100) (slack : 100 * ρ ≤ (g / (d : ℝ)) ^ 3) :
    ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ stride : ℕ in atTop, ∀ κ > (0 : ℝ),
      let m := stride * d
      ∃ e ∈ Ioc 0 κ, ∃ σ ∈ Ioc 0 e, ∃ q ∈ Ioc 0 e, ∃ τ ∈ Ioc 0 (e / (m * optimizer r)),
      ∀ᶠ k : ℕ in atTop, let L := (k : ℝ) + r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
          SampledRuns P r H ε θ e q τ g stride m := by
  let a := optimizer r
  let S := 2 * (1 - r) / a ^ 2
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have grow := root_grows hr
  have mesh : Tendsto (fun k : ℕ => k * d) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k pd) tendsto_id
  obtain ⟨C,pc,total⟩ := total_flux
  obtain ⟨θ,pt,run⟩ := strip_runs hr hu ph pe
  refine ⟨θ,pt,?_⟩
  filter_upwards [grid_scale (a := a) ps pg pd fine small slack,mesh.eventually run]
    with stride grid select
  intro κ pk m
  let η := 10 * (S + 1) / m
  have pm : 0 < m := grid.period
  have pη : 0 < η := by unfold η; positivity
  obtain ⟨c,p,choose'⟩ := grid.accuracy pa ps
  obtain ⟨e,ce,σ,cs,q,cq,τ,ct,boards⟩ := select (min κ c) (lt_min pk p)
  have acc := choose' e ⟨ce.1,ce.2.trans (min_le_right ..)⟩
  refine ⟨e,⟨ce.1,ce.2.trans (min_le_left ..)⟩,σ,cs,q,cq,τ,ct,?_⟩
  filter_upwards [boards,(large_side hr).eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 2),grow.eventually (eventually_ge_atTop (8 * √(2 * a))),
    grow.eventually (eventually_ge_atTop (4 * a / (√(2 * a) / 2))),
    grow.eventually (eventually_ge_atTop (2 * a / q)),
    grow.eventually (eventually_ge_atTop (8 * (m * a) / (1 / m * √(2 * a)))),
    grow.eventually (eventually_ge_atTop (3 * (g * (stride / (m : ℝ))) / (ρ * S * a))),
    grow.eventually (eventually_ge_atTop (8 * ((2 * g * stride + 1 : ℕ) : ℝ) / η)),
    grow.eventually (eventually_ge_atTop (C * M / η))]
    with k use hl hx radius wide low tall large big size
  intro L n P three cheap
  apply (use P three cheap).sample hu ph hl cq ct grid acc hx radius wide low tall large big
  intro δ hp cap
  let x := rootScale L
  have one : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have bound : P.waste ≤ M * x ^ 18 := by
    rw [(root_laws hl).2.1] at cheap
    exact cheap.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (cs.2.trans acc.unit))
      (pow_nonneg (zero_le_one.trans one) 18))
  have cost : C * P.waste ≤ η * x ^ 24 := by
    have scaled := (div_le_iff₀' pη).mp (size.trans (le_self_pow₀ one (by decide : 6 ≠ 0)))
    apply (mul_le_mul_of_nonneg_left bound pc.le).trans
    linarith only [mul_le_mul_of_nonneg_right scaled (pow_nonneg (zero_le_one.trans one) 18)]
  exact (total P (zero_le_one.trans hl) hp hs _).trans (ENNReal.ofReal_le_ofReal cost)

end SquarePacking.WastedSpace.SharpWaste.Gap
