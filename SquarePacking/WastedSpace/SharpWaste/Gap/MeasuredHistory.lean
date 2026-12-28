module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Normalized raw history on the same clock as the variation estimate -/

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

theorem measured_history
    {v t short E rate b allowance : ℝ} (hrate : rate = a / x ^ 12)
    (Msh : BandMesh f R false side p q y l u B H (τ * x ^ 12) t short S η E g stride
      (stride * d) v e rate b allowance ok)
    (pair : TransversePair (f true).flow (f false).flow)
    (clean : CleanBits P .vertical p Q bit)
    (board : Icc 0 L ⊆ Icc s r) (hx : 1 ≤ x) (pa : 0 < a)
    (pk : 0 < stride) (pd : 0 < d) (na : 0 ≤ A')
    (nt : 0 ≤ τ) (time : τ ≤ 1 / ((stride * d : ℕ) * a))
    (wide : 2 * (d * a) ≤ x)
    (step : |stride * v| = x ^ 12 / (d * a))
    (size : |stride * v| ≤ R' * x ^ 12)
    (area : volume Q ≤ ENNReal.ofReal (A' * x ^ 24))
    (flux : (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (x ^ 24))
    (test : ∀ z, ok z → HistoryTest f y (τ * x ^ 12) (R' * x ^ 12) (1 / x ^ 2)
      (x ^ 11) width U Q z) :
    Msh.history ≤ ENNReal.ofReal (historyFactor A' S / (d * a) * x ^ 36) := by
  subst rate
  have nn : Msh.timed.card ≤ Msh.nodes.m := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card (show Msh.timed ⊆ Finset.range Msh.nodes.m from Finset.filter_subset ..))
  have bound := Msh.history_le (j := false) (f := f) (Q := Q) (cost := x ^ 11) (width := width)
    (U := U) pair clean board size (fun z h => ⟨(test z h).1,(test z h).2⟩)
  rw [step] at bound
  exact (bound.trans (historyCost_mono nn area flux)).trans (history_price hx pa pd na nt wide
    (history_nodes (zero_lt_one.trans_le hx) pa pk pd time Msh.count))

theorem tick_length {v : ℝ} (pos : 0 < x) (pa : 0 < a) (pk : 0 < stride) (pd : 0 < d)
    (ev : v = clockShift .horizontal side positive (x ^ 12 / ((stride * d : ℕ) * a))) :
    |stride * v| = x ^ 12 / (d * a) := by
  subst v
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rcases clock_sign .horizontal side positive (x ^ 12 / ((stride * d : ℕ) * a)) with eq|eq <;>
    simp only [eq,abs_neg,abs_of_pos (by positivity : 0 < x ^ 12 / ((stride * d : ℕ) * a))] <;>
    push_cast <;> field_simp

end SquarePacking.WastedSpace.SharpWaste.Gap
