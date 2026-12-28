module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform cost of the high term, with the board limit taken at fixed mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

section

variable {x a b S err w Δ : ℝ} {g d : ℕ}

/-- This extra size test is imposed on the board only after fixing b and d. -/
theorem tick_error_small (hx : 1 ≤ x) (pa : 0 < a) (pd : 0 < d)
    (wide : d * a ≤ x) (large : 2 * (d * a) + 6 ≤ b ^ 3 * x)
    (step : |Δ| = x ^ 12 / (d * a)) :
    tickError x Δ ≤ b ^ 3 * |Δ| := by
  have px := zero_lt_one.trans_le hx
  have near : x ^ 11 ≤ |Δ| := by
    rw [step,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left wide (pow_nonneg px.le 11)]
  have speed : (1 / x ^ 2) ^ 2 ≤ 1 / x := by
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le px (le_self_pow₀ hx (by decide))
  have part : 2 * (1 / x ^ 2) ^ 2 * (|Δ| + 2 * x ^ 11) ≤ 2 * (1 / x) * (3 * |Δ|) :=
    mul_le_mul (by linarith only [speed]) (by linarith only [near]) (by positivity) (by positivity)
  apply (add_le_add le_rfl part).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ((div_le_iff₀ px).mpr large) (abs_nonneg _))
  rw [step]
  field_simp
  exact le_of_eq (by ring)

private theorem price_bound (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (ne : 0 ≤ err)
    (pb : 0 < b) (sb : b ≤ 1) :
    let r := 4 * a / x ^ 12
    let T := a / x ^ 12 * (S * x ^ 24)
    let D := b * x ^ 12 / a
    let F := r * (err * x ^ 24)
    2 * (r * (2 * err * x ^ 36) +
      (b ^ 3 * D * (2 * T + F) + D * (8 * b ^ 3 * T + F))) +
      10 * T * (r * (D * (2 * (2 * b ^ 2 * x ^ 12 / a)))) ≤
      (16 * (a + 1) * err + 180 * b ^ 3 * S) * x ^ 24 := by
  intro r T D F
  have b4 : b ^ 4 ≤ b ^ 3 := pow_le_pow_of_le_one pb.le sb (by decide)
  have b1 := mul_le_mul_of_nonneg_right sb ne
  have b2 := mul_le_mul_of_nonneg_right (pow_le_one₀ pb.le sb (n := 4)) ne
  have b3 := mul_le_mul_of_nonneg_right b4 ps.le
  apply le_trans (b := (16 * a * err + 8 * b ^ 4 * err + 8 * b * err +
      20 * b ^ 4 * S + 160 * b ^ 3 * S) * x ^ 24)
  · unfold F D r T
    apply le_of_eq
    field_simp
    ring
  exact mul_le_mul_of_nonneg_right (by linarith only [b1,b2,b3]) (by positivity)

theorem ordinary_price (px : 0 < x) (pa : 0 < a) (ps : 0 < S)
    (ne : 0 ≤ err) (pb : 0 < b) (sb : b ≤ 1) (pd : 0 < d)
    (step : |Δ| = x ^ 12 / (d * a)) (len : b = g / (d : ℝ))
    (clock : tickError x Δ ≤ b ^ 3 * |Δ|) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    {R B V Z J : ℝ≥0∞} (rate : R ≤ ENNReal.ofReal (4 * a / x ^ 12))
    (base : B ≤ ENNReal.ofReal (2 * err * x ^ 36))
    (flux : 24 * g * V ≤ ENNReal.ofReal (err * x ^ 24))
    (cost : Z ≤ ENNReal.ofReal (8 * b ^ 3 * (a / x ^ 12 * (S * x ^ 24))))
    (jumps : J ≤ ENNReal.ofReal (10 * (a / x ^ 12 * (S * x ^ 24)))) :
    let T := a / x ^ 12 * (S * x ^ 24)
    let F := R * (g * V)
    2 * (R * B + (ENNReal.ofReal (g * tickError x Δ) * (ENNReal.ofReal (T + b ^ 3 * T) + F) +
        ENNReal.ofReal (g * |Δ|) * (Z + F))) +
      J * (R * ENNReal.ofReal (g * |Δ| * (2 * w))) ≤
      ENNReal.ofReal ((16 * (a + 1) * err + 180 * b ^ 3 * S) * x ^ 24) := by
  intro T F
  let D := b * x ^ 12 / a
  have duration : g * |Δ| = D := by unfold D; rw [step,len]; field_simp
  have short : g * tickError x Δ ≤ b ^ 3 * D := by
    rw [← duration,mul_left_comm (b ^ 3)]
    exact mul_le_mul_of_nonneg_left clock (Nat.cast_nonneg _)
  have small : g * V ≤ ENNReal.ofReal (err * x ^ 24) := by
    rw [mul_assoc] at flux
    exact (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 24)).trans flux
  have corr := mul_le_mul' rate small
  have pt : 0 < T := by unfold T; positivity
  have total : T + b ^ 3 * T ≤ 2 * T := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ pb.le sb (n := 3)) pt.le]
  have win : g * |Δ| * (2 * w) ≤ D * (2 * (2 * b ^ 2 * x ^ 12 / a)) := by
    rw [← duration]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left window (by norm_num)) (by positivity)
  apply (add_le_add (mul_le_mul_right (add_le_add (mul_le_mul' rate base)
    (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal short)
      (add_le_add (ENNReal.ofReal_le_ofReal total) corr))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal duration.le) (add_le_add cost corr)))) 2)
    (mul_le_mul' jumps (mul_le_mul' rate (ENNReal.ofReal_le_ofReal win)))).trans
  unfold D T
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (price_bound px pa ps ne pb sb)

end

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

variable {pad w radius err W β width ζ : ℝ} {k' : ℕ} {U : Set ℝ}

/-- Uniform high-source cost for ordinary blocks on the measured mesh.
After fixing the mesh, the history and flux tolerance ζ can be made arbitrarily
small. The cubic coefficient is independent of the duration b and of the
number of fine observations. The smooth low term remains on the same anchors. -/
theorem ordinary_estimate (ready : Ready P δ x p a S η τ radius err W pad d k')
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
    (half : 1 / (d : ℝ) ≤ 1 / 2) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ζ) (flux : 24 * g * (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (ζ * x ^ 24))
    (base : Msh.blockHistory ≤ ENNReal.ofReal (2 * ζ * x ^ 36))
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    let σ := 4 * a / x ^ 12
    (∑ i ∈ I, Msh.ordinaryVariation pad w i (binarySource P β σ)) ≤
      ENNReal.ofReal ((16 * (a + 1) * ζ + 180 * b ^ 3 * S) * x ^ 24) +
      ∑ i ∈ I, Msh.ordinaryVariation pad w i (phaseSource P β σ) := by
  intro σ
  have px := zero_lt_one.trans_le hx
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  obtain ⟨cost,jumps,_⟩ := Msh.mesh.estimates pb sb (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)
  apply (Msh.ordinary_budget ready hl hs eq shape hy board test step pw px pg sub).trans
  refine add_le_add_left (ordinary_price px pa ps ne pb sb pd step len
    (tick_error_small hx pa pd wide large step) window
    (ENNReal.ofReal_le_ofReal (high_rate px pa pp tilt)) base flux
    (ENNReal.ofReal_le_ofReal cost) ?_) _
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal jumps

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
