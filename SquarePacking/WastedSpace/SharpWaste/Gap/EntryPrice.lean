module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EntryError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated error bound for the first-entry prediction -/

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

namespace BandMesh


variable {pad w radius err W β width ζ : ℝ} {k' : ℕ} {U : Set ℝ}

/-- On any selected growth blocks the physical error after first entry
fits the ordinary phase budget. The two terms use the same beginning
of the block as the averaging windows. -/
theorem entry_price (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (pw : 0 < w)
    (hx : 1 ≤ x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (wide : d * a ≤ x) (large : 2 * (d * a) + 6 ≤ b ^ 3 * x)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (half : 1 / (d : ℝ) ≤ 1 / 2)
    (ne : 0 ≤ ζ) (flux : 24 * g * (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (ζ * x ^ 24))
    (base : Msh.blockHistory ≤ ENNReal.ofReal (2 * ζ * x ^ 36))
    (cheap : 16 * (a + 1) * ζ ≤ b ^ 3)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) (growth : I ⊆ Msh.growth)
    {V : ℕ → Set ℝ} (mv : ∀ i ∈ I, MeasurableSet (V i))
    (keep : ∀ i ∈ I, V i ⊆ Msh.trimmed pad w i (i + g)) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let σ := 4 * a / x ^ 12
    let low := fun i => physicalTurns F G (phaseSource P β σ) (c i) (c (i + g))
    let raw := fun i => physicalTurns F G (binarySource P β σ) (c i) (c (i + g))
    (∑ i ∈ I, ∫⁻ z in windowPoints w (V i),
      ENNReal.ofReal |raw i z - (Msh.entryTurns β i z + low i z)|) ≤
      ENNReal.ofReal ((1 + 180 * S) * b ^ 3 * x ^ 24) := by
  intro F G c σ low raw
  have px := zero_lt_one.trans_le hx
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have cost := (Msh.mesh.estimates pb sb (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)).1
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have tick := tick_error_small hx pa pd wide large step
  have cap := tick.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ pb.le sb))
  have price := ordinary_price (w := 0) (J := 0) px pa ps ne pb sb pd step len tick
    (by positivity) (ENNReal.ofReal_le_ofReal (high_rate px pa pp tilt)) base flux
    (ENNReal.ofReal_le_ofReal cost) zero_le
  dsimp only at price
  rw [zero_mul,add_zero] at price
  apply le_trans _ (price.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (show 16 * (a + 1) * ζ + 180 * b ^ 3 * S ≤ (1 + 180 * S) * b ^ 3 from
      by linarith only [cheap]) (by positivity))))
  apply (Finset.sum_le_sum (fun i hi => Msh.entry_error ready hl hs eq shape hy board test step
    (sub hi) pw cap (mv i hi) ((keep i hi).trans Msh.trimmed_padded))).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_right (add_le_add (mul_le_mul_right (Msh.ordinary_history_sum sub) _)
    ((mul_le_mul_right (Msh.growth_withdrawals pair pg sub growth) _).trans le_add_self)) _

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
