module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Initial readings at resets immediately following gaps -/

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

variable {β pad radius W err width : ℝ} {k' : ℕ} {U : Set ℝ}

/-- A post-gap reset may have no observed predecessor block. Move the
start of its test back one step, leaving its final section unchanged. -/
theorem across_returns {m w M₀ sign H θ ε : ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (size : L = x ^ 30) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (str : StripControl P (f false).flow x y sign H θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x H θ)
    (outward : ∀ z ∈ insideSpan L y side, sign * (z - y) ≤ 0)
    (nh : 0 ≤ H) (st : θ ∈ Ioc 0 1) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (span : u - l ≤ (S + 1) * x ^ 24)
    (off : Msh.OffReadings (4 * a / x ^ 12))
    (hx : 1 ≤ x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)))
    (pg : 0 < g) (pk : 0 < stride) (pd : 0 < d)
    (pb : 0 < b) (sb : b ≤ 1) (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2)
    (nm : 0 ≤ m) (margin : m ≤ M₀ * b * x ^ 12 / a) (pw : 0 < w)
    (window : w ≤ 2 * b ^ 2 * x ^ 12 / a) (ne : 0 ≤ ε) (na : 0 ≤ η) (nt : 0 ≤ τ)
    (cost : err ∈ Icc 0 (b ^ 3)) (low : lowPrice a (128 * S + 1) ε (η + 2 * τ) x d ≤ b)
    (large : 25600 * √(2 * a) * (128 * S + 1) ≤ b * x ^ 6)
    (flux : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24)) :
    let T := Msh.traceValue β (b ^ 2) m w
    (∑ i ∈ Msh.gaps, T (i + 1) (i + 1 + g)) ≤ (∑ i ∈ Msh.gaps, T i (i + (1 + g))) +
      ENNReal.ofReal ((128 * S + 7 + (16 + 4 * M₀) / a + 6 * π) * b ^ 3 * x ^ 24) := by
  intro T
  have px := zero_lt_one.trans_le hx
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have small : p ≤ π := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
  have gain := Msh.gap_gains pair px pa ps pb pk pd sb fine half pp small tilt.1
    ((le_mul_of_one_le_left zero_le fg).trans flux)
  have drift := Msh.across_drift ready hl size hs eq shape hy str thin outward nh nm pw
    hx pa ps pp tilt.1 tilt.2 pg pk pd pb sb window ne na nt low large
    (flux.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (by positivity) (pow_le_one₀ pb.le sb))))
  apply (Msh.across_transport ready hl hs eq shape pk pd hy board test step span off pb sb
    nm pw).trans
  rw [add_assoc]
  exact add_le_add le_rfl (across_price px pa ps pb sb nm pw.le cost margin window
    (thin.count px nh st) gain drift)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
