module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryWindow
import Mathlib.Tactic.Linarith

/-! # Summing the high contribution over a common family of ordinary windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

open scoped Interval

namespace BandMesh

variable {pad w radius err W β width : ℝ} {i k' : ℕ} {U : Set ℝ}

/-- The two clocks differ only by the nominal duration charged to growth
deletions and the endpoint cost of reset blocks. -/
private theorem choose_clock {I J : Finset ℕ} {g : ℕ} {w Δ E : ℝ} {k : ℝ≥0∞}
    {H D B Q : ℕ → ℝ≥0∞} (ne : 0 ≤ E)
    (price : ∀ i ∈ I, ∀ m : ℝ, B i ≤
      2 * (k * H i + ENNReal.ofReal (g * (E + |Δ - m|)) * (k * D i)) +
      k * ENNReal.ofReal (g * |m| * (2 * w)) + Q i) :
    ∑ i ∈ I, B i ≤
      2 * (k * (∑ i ∈ I, H i) +
        (ENNReal.ofReal (g * E) * (k * ∑ i ∈ I, D i) +
          ENNReal.ofReal (g * |Δ|) * (k * ∑ i ∈ I ∩ J, D i))) +
      (I \ J).card * (k * ENNReal.ofReal (g * |Δ| * (2 * w))) + ∑ i ∈ I, Q i := by
  let a := ENNReal.ofReal (g * E)
  let b := ENNReal.ofReal (g * |Δ|)
  let c := k * ENNReal.ofReal (g * |Δ| * (2 * w))
  have point (i) (hi : i ∈ I) : B i ≤
      2 * (k * H i + (a * (k * D i) + b * (k * (if i ∈ J then D i else 0)))) +
      (if i ∉ J then c else 0) + Q i := by
    by_cases hj : i ∈ J
    · have lo := price i hi 0
      rw [sub_zero,mul_add (g : ℝ),ENNReal.ofReal_add (by positivity) (by positivity),
        add_mul] at lo
      simpa [hj,a,b] using lo
    simpa [hj,a,c] using price i hi Δ
  have kept : (∑ i ∈ I, if i ∈ J then D i else 0) = ∑ i ∈ I ∩ J, D i := by
    rw [← Finset.sum_filter,show I.filter (· ∈ J) = I ∩ J by ext; simp]
  have reset : (∑ i ∈ I, if i ∉ J then c else 0) = (I \ J).card * c := by
    rw [← Finset.sum_filter,show I.filter (· ∉ J) = I \ J by ext; simp,
      Finset.sum_const,nsmul_eq_mul]
  apply (Finset.sum_le_sum point).trans
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,kept,reset]
  exact le_rfl

/-- The withdrawal error uses the small budget on growth blocks, and the full
budget times the clock error on arbitrary blocks. Only resets have endpoint cost.
The remaining mean turns use the low smooth source on exactly the same windows. -/
theorem ordinary_budget (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (pw : 0 < w) (px : 0 < x) (pg : 0 < g)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    let σ := 4 * a / x ^ 12
    let Δ := stride * v
    let factor := ENNReal.ofReal (1 - cos p)
    let T := a / x ^ 12 * (S * x ^ 24)
    let flux := factor * (g * ∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t)
    (∑ i ∈ I, Msh.ordinaryVariation pad w i (binarySource P β σ)) ≤
      2 * (factor * Msh.blockHistory +
        (ENNReal.ofReal (g * tickError x Δ) * (ENNReal.ofReal (T + b ^ 3 * T) + flux) +
          ENNReal.ofReal (g * |Δ|) * (ENNReal.ofReal Msh.mesh.exceptional + flux))) +
      Msh.mesh.jumps.card * (factor * ENNReal.ofReal (g * |Δ| * (2 * w))) +
      ∑ i ∈ I, Msh.ordinaryVariation pad w i (phaseSource P β σ) := by
  intro σ Δ factor T flux
  have pair : TransversePair (f true).flow (f false).flow := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have ne : 0 ≤ tickError x Δ := by unfold tickError; positivity
  have cost := choose_clock (J := Msh.growth) (g := g) (k := factor) (Δ := Δ)
    (w := w) (H := Msh.ordinaryHistory) (D := Msh.withdrawals)
    (B := fun i => Msh.ordinaryVariation pad w i (binarySource P β σ))
    (Q := fun i => Msh.ordinaryVariation pad w i (phaseSource P β σ)) (I := I) ne
    (fun i hi => Msh.ordinary_window ready hl hs eq shape hy board test step pw (sub hi))
  have resets : ((I \ Msh.growth).card : ℝ≥0∞) ≤ Msh.mesh.jumps.card :=
    Nat.cast_le.mpr (Msh.nodes.whole_resets sub Msh.mesh.jumps)
  have growth := Msh.growth_withdrawals pair pg
    (Finset.inter_subset_left.trans sub) (Finset.inter_subset_right (s₁ := I) (s₂ := Msh.growth))
  exact cost.trans (add_le_add_left (add_le_add (mul_le_mul_right
    (add_le_add (mul_le_mul_right (Msh.ordinary_history_sum sub) _)
      (add_le_add (mul_le_mul_right (Msh.total_withdrawals pair pg sub) _)
        (mul_le_mul_right growth _))) _) (mul_le_mul_left resets _)) _)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
