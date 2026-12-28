module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SourceEstimates
import Mathlib.Tactic.Linarith

/-! # Phase estimates uniform in the clock, band and omitted strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

open scoped Topology

/-- Apply the strip allowance with the full phase rate. This does not
multiply the derivative integral by the time spent in any gap. -/
theorem StripControl.phase {s c sign H θ ε R : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) s}
    (str : StripControl P F x c sign H θ ε)
    (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (pe : 0 ≤ ε) (size : |γ| * x ^ 6 ≤ 2 * R)
    {ι : Type} (I : Finset ι) (a b : ι → ℝ) (thin : Thin I a b x H θ)
    (Y : Set Point) (bound : ℝ) (my : MeasurableSet Y) (box : ∀ z ∈ Y, ‖z‖ ≤ bound)
    (side : ∀ z ∈ Y, sign * (z.2 - c) ≤ H * x ^ 12)
    (sub : Y ⊆ strips F I a b (H * x ^ 12)) :
    phaseVariation (phaseSource P γ δ) Y ≤ ENNReal.ofReal (10 * R * ε * x ^ 12) :=
  shape.variation hl hs pe size (.inl rfl) (str I a b thin Y bound my box side sub)

/-- The high sign and low estimates are fixed before selecting any
leaves. The strip bound can then be used on that same choice of clock. -/
def PhaseBand (P : Packing (Fin n) L L) (r H ε γ : ℝ) :=
  let x := rootScale L
  let a := optimizer r
  let c := √(2 * a)
  let d := 4 * a / x ^ 12
  ∀ {δ p q B u b : ℝ} {positive : Bool},
    ClockBoard P δ p x a r q B u b positive → 4 * p ≤ 1 / x ^ 2 →
    |γ| = p ∧ PhaseAngles P δ d γ ∧
    (∀ z, |phaseSource P γ d z| ≤ 48 * c * a / x ^ 18) ∧
    ∀ y, phaseVariation (phaseSource P γ d) {z | |z.1 - y| ≤ H * x ^ 24} ≤
      ENNReal.ofReal (10 * c * ε * x ^ 12)

theorem phase_band {r H ε : ℝ} (hr : 0 < r) (hu : r < 1) (ph : 0 ≤ H) (pe : 0 < ε)
    {k n : ℕ → ℕ} (P : ∀ i, Packing (Fin (n i)) (k i + r) (k i + r))
    (grow : Tendsto k atTop atTop) (three : ∀ i, (P i).UsesAtMost 3)
    (conv : Tendsto (fun i => (P i).waste / (k i + r) ^ (3 / 5 : ℝ))
      atTop (𝓝 (coefficientAt r))) :
    ∀ᶠ i : ℕ in atTop, ∃ γ, PhaseBand (P i) r H ε γ := by
  obtain ⟨u,pu,sign⟩ := phase_angles hr hu
  obtain ⟨v,pv,bands⟩ := band_derivative hr hu ph pe
  filter_upwards [grow.eventually sign,grow.eventually bands,conv.eventually
    (gt_mem_nhds (lt_add_of_pos_right (coefficientAt r) pu)),conv.eventually
    (gt_mem_nhds (lt_add_of_pos_right (coefficientAt r) pv))] with i fixed use low cheap
  let L : ℝ := k i + r
  let x := rootScale L
  have hl : 0 < L := by unfold L; positivity
  have px : 0 < x := by unfold x rootScale; positivity
  obtain ⟨γ,choice⟩ := fixed (P i) (three i) ((div_le_iff₀ (by positivity)).mp low.le)
  have bound := use (P i) (three i) ((div_le_iff₀ (by positivity)).mp cheap.le)
  refine ⟨γ,?_⟩
  intro δ p q B u b positive board small
  let c := √(2 * optimizer r)
  obtain ⟨eq,shape⟩ := choice board small
  have size : |γ| * x ^ 6 ≤ 2 * c := by rw [eq]; exact board.1.2
  refine ⟨eq,shape,shape.low_size hl.le board.cut.2 (optimizer_pos hu) px size,?_⟩
  intro y
  have h := bound false y
  have width : L ^ (4 / 5 : ℝ) = x ^ 24 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have scale : L ^ (3 / 5 : ℝ) = x ^ 18 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have cut : L ^ (2 / 5 : ℝ) = x ^ 12 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  change velocityMass _ _ _ {z | |z.1 - y| ≤ H * L ^ (4 / 5 : ℝ)} ≤
    ENNReal.ofReal (ε * L ^ (3 / 5 : ℝ)) at h
  rw [width,scale] at h
  rw [show ((k i : ℝ) + r) ^ (2 / 5 : ℝ) = x ^ 12 from cut] at h
  exact shape.variation hl.le board.cut.2 pe.le size (.inr rfl) h

end SquarePacking.WastedSpace.SharpWaste.Gap
