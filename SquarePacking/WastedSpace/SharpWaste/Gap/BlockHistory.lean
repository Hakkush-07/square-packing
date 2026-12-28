module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OriginHistory
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandHistory
import Mathlib.Tactic.Linarith

/-! # Transport charges for the measured sample in block coordinates -/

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
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R j side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)

namespace BandMesh

def gridLabel (i : ℕ) := (f j).flow.label (Msh.base + i * (stride * v), y)

def firstLabel (i : ℕ) := Msh.gridLabel (Msh.nodes.origin i)

theorem grid_order : Monotone Msh.gridLabel ∨ Antitone Msh.gridLabel := by
  have mono := (ordered_labels (f j).flow y).monotone
  rcases le_total 0 (stride * v) with le|le
  · exact .inl fun _ _ h => mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) le))
  exact .inr fun _ _ h => mono (add_le_add le_rfl
    (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr h) le))

def blockHistory :=
  ∑ i ∈ Msh.timed, ∫⁻ z, originHistory P (axis (!j)) p (f (!j)).flow (f j).flow
    (Msh.intervals i) side (Msh.firstLabel i) (Msh.labelsAt i) (Msh.labelsAt (i + 1)) z

def cutLoss :=
  ∑ i ∈ Msh.timed, ∫⁻ z in changedSpan (f (!j)).flow (f j).flow L y (Msh.firstLabel i)
    (Msh.labelsAt i), leafJac (f (!j)).flow (f j).flow (Msh.firstLabel i) z

theorem cut_loss (pair : TransversePair (f (!j)).flow (f j).flow)
    (pg : 0 < g) (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) :
    Msh.cutLoss ≤ 24 * g * ∫⁻ t,
      lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t :=
  span_charge pair (speed_line hl hp hs pair.smooth) Msh.nodes Msh.grid_order pg L y

theorem block_history {radius A cost width : ℝ} {U : Set ℝ}
    (pair : TransversePair (f (!j)).flow (f j).flow) (pg : 0 < g) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r) (size : |stride * v| ≤ radius)
    (test : ∀ z, ok z → FlightTest (f (!j)).flow (f j).flow r y radius A cost width U z) :
    Msh.blockHistory ≤ Msh.history + ENNReal.ofReal (2 * (|stride * v| + 2 * cost)) *
      (g * ∫⁻ t,
        lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) := by
  refine origin_history pair Msh.nodes Msh.grid_order pg hy Msh.intervals side ?_
  intro i hi z hz
  have diff : |Msh.heights (i + 1) - Msh.heights i| = |stride * v| := by
    rw [heights,Msh.nodes.timed hi,add_sub_cancel_left]
  have step := (test _ (Msh.retained i).1).2 _ (diff.trans_le size) z (board hz)
  rw [diff] at step
  exact step.1

/-- The width and occupation charges are expressed in their respective
physical scales. This is useful when the observation count has already
been fixed and the board size is still free. -/
theorem transferred {radius speed width err : ℝ} {U : Set ℝ}
    (pair : TransversePair (f (!j)).flow (f j).flow) (pg : 0 < g)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r) (hx : 1 ≤ x) (size : |stride * v| ≤ radius)
    (step : |stride * v| ≤ x ^ 12) (ne : 0 ≤ err)
    (test : ∀ z, ok z → FlightTest (f (!j)).flow (f j).flow r y radius speed (x ^ 11) width U z)
    (small : 24 * g * (∫⁻ t,
      lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) ≤
        ENNReal.ofReal (err * x ^ 24))
    (raw : Msh.history ≤ ENNReal.ofReal (err * x ^ 36)) :
    Msh.cutLoss ≤ ENNReal.ofReal (err * x ^ 24) ∧
      Msh.blockHistory ≤ ENNReal.ofReal (2 * err * x ^ 36) := by
  have px := zero_lt_one.trans_le hx
  refine ⟨(Msh.cut_loss pair pg hl hp hs).trans small,
    (Msh.block_history pair pg hy board size test).trans ?_⟩
  have bound : ENNReal.ofReal (2 * (|stride * v| + 2 * x ^ 11)) ≤
      ENNReal.ofReal (x ^ 12) * 24 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [pow_le_pow_right₀ hx (by decide : 11 ≤ 12),pow_nonneg px.le 12])
  apply (add_le_add raw (mul_le_mul_left bound _)).trans
  rw [mul_assoc,← mul_assoc (24 : ℝ≥0∞)]
  apply (add_le_add le_rfl (mul_le_mul_right small _)).trans
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
