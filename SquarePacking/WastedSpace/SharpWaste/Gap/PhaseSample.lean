module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MaskWidth
public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryRuns
import Mathlib.Tactic.Linarith

/-! # A common measured sample for occupation, growth phase and all off readings -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {l u a e R' A' width : ℝ} {positive side : Bool} {g stride d : ℕ}
    {U : Set ℝ} {Q : Set Point} {bit : Point → ℝ} {ok : ℝ → Prop}

/-- The extra off test is supplied by history_runs. We can still prescribe
a neighborhood test, for example on the labels used for horizontal flatness.
All estimates concern the same displacement, label set and interval chain. -/
theorem HistoryAvailable.phase_sample {radius err β κ H θ : ℝ} {Q' : Set Point}
    (hist : HistoryAvailable f R p q a S η τ B y l u e radius err positive g stride d)
    (thin : ThinSamples f y H θ a η e positive g stride d)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (px : 0 < x) (pa : 0 < a)
    (pk : 0 < stride) (pd : 0 < d) (ct : τ ∈ Ioc 0 (κ / ((stride * d : ℕ) * a)))
    (eq : |β| = p) (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (clear : OffSlope P δ (4 * a / x ^ 12) p Q')
    (safe : OffLines (η * x ^ 24 / 4) (AvoidsArea (f false).flow L y (τ * x ^ 12) Q'))
    (side : Bool) (mu : MeasurableSet U) (pw : 0 < width)
    (labels : ENNReal.ofReal (2 * (2 * (radius * x ^ 12))) * volume U ≤
      ENNReal.ofReal width * ENNReal.ofReal (η * x ^ 24 / 4)) :
    let m := stride * d
    let w := x ^ 12 / (m * a)
    let L₀ := η * x ^ 24
    let len := g * (stride / (m : ℝ))
    ∃ Q bit, CleanBits P .vertical p Q bit ∧
    ∃ mesh : BandMesh f R false side p q y l u (B * x ^ 12) L₀ (τ * x ^ 12) (2 * len)
      η S η L₀ g stride m (clockShift .horizontal side positive w) e (a / x ^ 12) len L₀
      (fun z => HistoryTest f y (τ * x ^ 12) (radius * x ^ 12) (1 / x ^ 2)
        (x ^ 11) width U Q z ∧
          AvoidsArea (f false).flow L y (τ * x ^ 12) Q' z),
      mesh.history ≤ ENNReal.ofReal (err * x ^ 36) ∧
      mesh.cutLoss ≤ ENNReal.ofReal (err * x ^ 24) ∧
      mesh.blockHistory ≤ ENNReal.ofReal (2 * err * x ^ 36) ∧
      ENNReal.ofReal (1 - cos p) * mesh.expanding ≤
        ENNReal.ofReal (unionPrice a S len err * x ^ 24) ∧
      mesh.turnError β (4 * a / x ^ 12) ≤ ENNReal.ofReal (unionPrice a S len err * x ^ 24) ∧
      mesh.OffReadings (4 * a / x ^ 12) ∧
      Thin mesh.gaps mesh.gapStart mesh.gapEnd x H θ ∧
      (∀ I ⊆ Finset.range mesh.nodes.m,
        (∑ _i ∈ I, (2 * ENNReal.ofReal (τ * x ^ 12) + 2 * ENNReal.ofReal (τ * x ^ 12))) ≤
          ENNReal.ofReal (8 * κ * S * x ^ 24)) ∧
      ∀ w i, mesh.potential β (len ^ 2) w i ≤ ENNReal.ofReal (len ^ 2) * ENNReal.ofReal L₀ := by
  intro m w L₀ len
  obtain ⟨Q,bit,clean,pick⟩ := hist
  obtain ⟨mesh,raw,cut,block,un⟩ := pick side U mu width pw labels _ safe
  have cap : 4 * a / x ^ 12 ≤ π / 8 := by
    have lo := shape.2.1.trans shape.single.1
    unfold slopeCutoffAngle at hs
    linarith [pi_pos]
  exact ⟨Q,bit,clean,mesh,raw,cut,block,un,(mesh.predicted_turns eq hl shape.1 cap).trans un,
    mesh.readings clear (fun _ z => z.2),thin mesh,
    mesh.mask_width px pa pk (Nat.mul_pos pk pd) ct.1.le ct.2 rfl rfl,
    fun w => mesh.potential_bound β w (sq_nonneg _)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
