module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridPaths
import Mathlib.Tactic.Linarith

/-! # Cancellation on the sampled mesh without a covering hypothesis -/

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

variable {β radius err W pad width : ℝ} {k' N' : ℕ} {j : ℕ → ℕ} {U : Set ℝ}

def trimmed (pad w : ℝ) (i j : ℕ) :=
  let G := (f false).flow
  let A := velocity a x
  let strip := fun t => edge G A pad (Msh.labelsAt i) (Msh.labelsAt j) t
  Msh.anchors i w ∩ Ioo (strip 0) (L - strip L - w) ∩
    (Iio (y - strip y - w) ∪ Ioi (y + strip y))

theorem trimmed_measurable (pair : TransversePair (f true).flow (f false).flow)
    (w : ℝ) (nw : 0 ≤ w) (pad : ℝ) (i j : ℕ) : MeasurableSet (Msh.trimmed pad w i j) :=
  ((clippedAnchors_measurable pair _ _ _ nw Msh.fixed.1).inter measurableSet_Ioo).inter
    (measurableSet_Iio.union measurableSet_Ioi)

/-- Use any measurable subsets of the trimmed anchors. Dropping an
anchor charges its actual clipped cost. The transport cost has already
been absorbed in the tolerance, independently of this choice. -/
theorem grid_balance (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d) (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (band : u - l ≤ (S + 1) * x ^ 24)
    (order : Monotone j) (strict : StrictMonoOn j (Iic N')) (last : j N' ≤ Msh.nodes.m)
    (off : Msh.OffReadings (4 * a / x ^ 12)) {w clip : ℝ}
    (cap : clip ∈ Icc (0 : ℝ) 1) (pw : 0 < w) {Z : ℕ → Set ℝ}
    (mz : ∀ i ∈ Finset.range N', MeasurableSet (Z i))
    (sub : ∀ i ∈ Finset.range N', Z i ⊆ Msh.trimmed pad w (j i) (j (i + 1)))
    {q' : ℕ → Point → ℝ}
    (model : ∀ i ∈ Finset.range N', Prediction P δ (4 * a / x ^ 12) β (q' i))
    (Y : ℕ → Set ℝ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt ∘ j
    let V := fun i => Msh.anchors (j i) w
    let value := fun i => clippedValue (Msh.character β (j i)) clip w
    let buffer := fun i => V (i + 1) \ (carryX F G (c i) (c (i + 1)) '' Z i ∪ Y i)
    let change := fun i => ∫⁻ z in Z i,
      meanTurn (physicalTurns F G (q' i) (c i) (c (i + 1))) (offsetPairs w) z
    (∑ i ∈ Finset.range N', value i (V i \ Z i)) ≤
      ENNReal.ofReal clip * ENNReal.ofReal (η * x ^ 24) +
      (∑ i ∈ Finset.range N',
        (ENNReal.ofReal clip * volume (buffer i) + value (i + 1) (Y i))) +
      (ENNReal.ofReal (err * x ^ 24) +
        ENNReal.ofReal (2 * π) * ∑ i ∈ Finset.range N', change i) := by
  intro F G c V value buffer change
  have cover := (Msh.grid_paths ready hl hs eq shape pk pd hy board test step band
    order strict last).1
  let X := fun i => Interior G L (velocity a x) pad (c i) (c (i + 1))
  have padded (i) (hi : i ∈ Finset.range N') (z) (hz : z ∈ Z i) (t) (ht : t ∈ Icc 0 w) :
      z + t ∈ X i := by
    have mem := (sub i hi hz).1.2
    exact ⟨mem.1.le.trans (le_add_of_nonneg_right ht.1),
      (add_le_add_right ht.2 z).trans (le_sub_iff_add_le.mp mem.2.le)⟩
  have balance := Msh.physical_balance eq shape hl hs off cap.1 pw order last mz
    (fun _ _ => measurableSet_Icc) (R₀ := fun _ => ∅)
    (fun i hi _ hz => Or.inl (sub i hi hz).1.1) padded cover model Y
  simp only [show ∀ D : ℝ → ℂ, clippedValue D clip w ∅ = 0 from fun D => by simp [clippedValue],
    add_zero] at balance
  exact balance.trans (add_le_add le_rfl (add_le_add
    (ready.transport clip cap.2 _ (Msh.selected_count pk pd strict last)) le_rfl))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
