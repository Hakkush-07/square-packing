module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EntryError
public import SquarePacking.WastedSpace.SharpWaste.Gap.GapPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # From a separation of first visits to a separation of phases -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

/-- The step size can be signed and the order of the two visits is
irrelevant. Allow the full factor sixteen in the lower speed bound. -/
theorem visit_delay {I : ℕ → Set ℝ} {t : ℕ → ℝ → ℝ} {g s j : ℕ}
    {u v m b d : ℝ} (pb : 0 < b) (sb : b ≤ 1 / 128)
    (floor : 1 / d ≤ 16 * |m|) (cap : g * |m| ≤ 4 * b)
    (hu : First I u s) (hs : s ≤ g) (hv : First I v j) (hj : j ≤ g)
    (lag : b ^ 2 / 64 ≤ |(j : ℝ) - s| / d)
    (left : (∑ i ∈ Finset.range g, |t i u - m|) ≤ 4 * b ^ 4)
    (right : (∑ i ∈ Finset.range g, |t i v - m|) ≤ 4 * b ^ 4) :
    |visitTurns I t g u - visitTurns I t g v| ∈ Icc (b ^ 2 / 2048) (1 / 2) := by
  let a := visitTurns I t g u
  let c := visitTurns I t g v
  have err : |(a - c) - ((j : ℝ) - s) * m| ≤ 8 * b ^ 4 := by
    rw [show a - c - ((j : ℝ) - s) * m =
      (a - (g - (s : ℝ)) * m) - (c - (g - (j : ℝ)) * m) by ring]
    exact (abs_sub ..).trans ((add_le_add ((visit_clock hu hs).trans left)
      ((visit_clock hv hj).trans right)).trans_eq (by ring))
  have upperErr := (abs_sub_abs_le_abs_sub (a - c) _).trans err
  rw [abs_sub_comm] at err
  have lowerErr := (abs_sub_abs_le_abs_sub _ (a - c)).trans err
  rw [abs_mul] at lowerErr upperErr
  have lower := mul_le_mul_of_nonneg_left floor (abs_nonneg ((j : ℝ) - s))
  rw [div_eq_mul_one_div _ d] at lag
  have sep : |(j : ℝ) - s| ≤ (g : ℝ) := abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) j,show (s : ℝ) ≤ g by exact_mod_cast hs],
      by linarith [Nat.cast_nonneg (α := ℝ) s,show (j : ℝ) ≤ g by exact_mod_cast hj]⟩
  have upper := (mul_le_mul_of_nonneg_right sep (abs_nonneg m)).trans cap
  have small := pow_le_pow_left₀ pb.le sb 2
  have tiny := mul_le_mul_of_nonneg_right small (sq_nonneg b)
  change |a - c| ∈ _
  exact ⟨by linarith only [lowerErr,lag,lower,tiny],
    by linarith only [upperErr,upper,sb,tiny,small]⟩

/-- Check the first indices in the original coordinates. No measurable
choice of indices, common front direction or sign convention is needed. -/
def separatedEntries (I : ℕ → Set ℝ) (g : ℕ) (d b w z : ℝ) :=
  ∀ u ∈ endQuarters w, ∃ i ≤ g, ∃ j ≤ g,
    First I (z + u.1) i ∧ First I (z + u.2) j ∧ b ^ 2 / 64 ≤ |(j : ℝ) - i| / d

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

variable {pad w radius err W β width : ℝ} {i k' : ℕ} {U : Set ℝ}

theorem entry_delay_on_mesh (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a))
    (hi : i ∈ Msh.nodes.wholeStarts) (hx : 1 ≤ x) (pa : 0 < a) (pd : 0 < d)
    (wide : d * a ≤ x) (large : 2 * (d * a) + 6 ≤ b ^ 3 * x)
    (len : b = g / (d : ℝ)) (pb : 0 < b) (sb : b ≤ 1 / 128)
    (tilt : p * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)))
    {V : Set ℝ} (keep : V ⊆ Msh.paddedStarts pad w i (i + g))
    {z : ℝ} (hz : z ∈ V) (lag : separatedEntries (Msh.blockRun i) g d b w z) :
    ∀ u ∈ endQuarters w, |Msh.entryTurns β i (z + u.1) - Msh.entryTurns β i (z + u.2)| ∈
      Icc (b ^ 2 / 2048) (1 / 2) := by
  let κ := 1 - cos β
  let Δ := stride * v
  have px := zero_lt_one.trans_le hx
  have pp : 0 < p := by rw [← eq]; exact shape.1.trans_le shape.2.1
  have small : p ≤ π := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have nk : 0 ≤ κ := sub_nonneg.mpr (cos_le_one _)
  have sc : κ = 1 - cos p := by unfold κ; rw [← eq,cos_abs]
  have low : a ≤ 16 * κ * x ^ 12 := by
    rw [sc]
    linarith only [pow_le_pow_left₀ (by positivity) tilt.1 2,
      sq_sqrt (by positivity : 0 ≤ 2 * a),
      mul_le_mul_of_nonneg_right (turn_lower pp small) (pow_nonneg px.le 12)]
  have floor : 1 / (d : ℝ) ≤ 16 * |κ * Δ| := by
    rw [abs_mul,abs_of_nonneg nk,show |Δ| = _ from step]
    field_simp
    linarith only [low]
  have cap : g * |κ * Δ| ≤ 4 * b := by
    rw [abs_mul,abs_of_nonneg nk,show |Δ| = _ from step,len,sc]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (high_rate px pa pp tilt.2) (by positivity)) (Nat.cast_nonneg _))
    apply le_of_eq
    field_simp
  have clock := (Msh.padded_clock ready hl hs eq shape hy board test step hi Δ keep).2
  have cheap : κ * (g * (tickError x Δ + |Δ - Δ|)) ≤ 4 * b ^ 4 := by
    rw [sub_self,abs_zero,add_zero]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tick_error_small hx pa pd wide large step) (Nat.cast_nonneg g)) nk).trans
    rw [abs_mul,abs_of_nonneg nk] at cap
    linarith only [mul_le_mul_of_nonneg_right cap (pow_nonneg pb.le 3)]
  intro u hu
  obtain ⟨s,hs,j,hj,hit,late,sep⟩ := lag u hu
  obtain ⟨⟨a₁,a₂⟩,⟨c₁,c₂⟩⟩ := hu
  apply visit_delay pb sb floor cap hit hs late hj sep
  · exact (clock _ ⟨z,hz,_,⟨a₁,by linarith⟩,rfl⟩).trans cheap
  exact (clock _ ⟨z,hz,_,⟨by linarith,c₂⟩,rfl⟩).trans cheap

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
