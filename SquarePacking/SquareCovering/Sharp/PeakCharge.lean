module

public import SquarePacking.SquareCovering.Sharp.PartnerCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The horizontal half-variation charge on each side of the sampled column -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable {Q : ↥I → WindowProfile} {μ : ℝ} {Y : ℝ → ℝ} {U : Set ℝ}

open WastedSpace.SharpWaste.Charging

def highVar (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (W μ : ℝ) (Q : ↥I → WindowProfile) (U : Set ℝ) (i : ↥I) :=
  eVariationOn (fun v => cut μ ((Q i).clipped F (edge W i) v)) U

def highPrice (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (W μ : ℝ) (Q : ↥I → WindowProfile) (U : Set ℝ) (i : ↥I) :=
  (highVar F W μ Q U i).toReal / 2 + (Q i).floor / (Q i).M

def highCharge (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (W μ : ℝ) (Q : ↥I → WindowProfile) (U : Set ℝ) :=
  ∑ i, W * highPrice F W μ Q U i

def peakValue (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a W μ : ℝ) (Y : ℝ → ℝ) (Q : ↥I → WindowProfile) (U : Set ℝ) (y : ℝ) :=
  μ + cellValue W (fun i _ => highPrice F W μ Q U i) (entry F a Y y)

theorem price_nn (fits : OnGrid F r W Q) (i : ↥I) : 0 ≤ highPrice F W μ Q U i :=
  add_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
    (div_nonneg (fits i).1.nonneg (fits i).1.weight.pos.le)

namespace SpanSample

variable (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
include data

theorem peak_value (start : LaunchMap Y S p) (pw : 0 < W) (fits : OnGrid F r W Q)
    (nm : 0 ≤ μ) (U : Set ℝ) :
    Measurable (peakValue F a W μ Y Q U) ∧ (∀ y, 0 ≤ peakValue F a W μ Y Q U y) ∧
    (∫⁻ y in S, ENNReal.ofReal (peakValue F a W μ Y Q U y)) ≤
      ENNReal.ofReal μ * volume S + ENNReal.ofReal (1 + H) *
        ENNReal.ofReal (highCharge F W μ Q U) := by
  let v := cellValue W (fun i _ => highPrice F W μ Q U i)
  have mv : Measurable v := cell_measurable fun _ => measurable_const
  have nv (y) : 0 ≤ v y := cell_nonneg (fun i _ => price_nn fits i) _
  refine ⟨measurable_const.add (mv.comp (data.entry_measurable start)),
    fun y => add_nonneg nm (nv _), ?_⟩
  have eq (y) : ENNReal.ofReal (peakValue F a W μ Y Q U y) =
      ENNReal.ofReal μ + ENNReal.ofReal (v (entry F a Y y)) := ENNReal.ofReal_add nm (nv _)
  simp_rw [eq]
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  have bound := data.labels_integral start mv.ennreal_ofReal
  rw [show (∫⁻ y, ENNReal.ofReal (v y)) = ENNReal.ofReal (highCharge F W μ Q U)
    from cell_constant pw (price_nn fits)] at bound
  exact add_le_add le_rfl bound

theorem observed_le (start : LaunchMap Y S p) (pw : 0 < W) (fits : OnGrid F r W Q)
    (c : Covers t (rect L L)) (env : ∀ y, envelope t (a, y) ≤ T) (small : T ≤ δ)
    (limit : T ≤ μ) (j : Bool)
    (fin : ∀ i, highVar F W μ Q (uIcc a (ends j)) i ≠ ⊤)
    {y v : ℝ} (hy : y ∈ S) (hv : v ∈ uIcc a (ends j)) :
    observed F a W Y Q (v, y) ≤ peakValue F a W μ Y Q (uIcc a (ends j)) y := by
  obtain ⟨i, hi⟩ := (data.low y hy _ (start.step _ hy)).2.2.1
  change entry F a Y y ∈ labels W i at hi
  unfold observed peakValue
  dsimp only
  rw [cell_eval pw _ hi, cell_eval pw _ hi]
  have ht := (fits i).1.sample_cap c (data.ha.1.trans data.ha.2) data.hp data.hs env small limit
  have bound (u : ℝ) (h : u = a ∨ u = ends j) : (Q i).clipped F (edge W i) u ≤ μ := by
    rcases h with h|h
    · exact h.symm ▸ ht
    subst u
    have eq := (data.out j).range
    rw [(fits i).1.clipped_zero data.hp data.hs (by
      split at eq
      · exact .inr (by linarith [eq.1])
      · exact .inl (by linarith [eq.2]))]
    exact ((envelope_bounds t _).1.trans (env 0)).trans limit
  have k := WindowProfile.peak_on hv (bound _ (min_choice ..)) (bound _ (max_choice ..))
  have price := ENNReal.toReal_mono (fin i) k
  rw [ENNReal.toReal_ofReal'] at price
  unfold highPrice
  linarith only [(le_max_left _ _).trans price]

end SpanSample

end SquarePacking.SquareCovering.Sharp
