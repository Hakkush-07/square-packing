module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshStarts
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Realizing the discrete mesh on the outward band -/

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

/-- The test on leaf heights can be chosen after the band and the
matched fields. In particular it can depend on their exceptional sets. -/
def MeshAvailable (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (p q a S η τ B z i u b : ℝ) (positive : Bool)
    (g stride m : ℕ) :=
  let w := x ^ 12 / (m * a)
  let H := η * x ^ 24
  let len := g * (stride / (m : ℝ))
  ∀ side : Bool, ∀ ok : ℝ → Prop, OffLines H ok →
    Nonempty (BandMesh f R false side p q z i u (B * x ^ 12) H (τ * x ^ 12) (2 * len)
      η S η H g stride m (clockShift .horizontal side positive w) b (a / x ^ 12) len H ok)

/-- Both choices of side are possible. The eventual phase test uses
the side directed away from the other principal interval. -/
theorem mesh_band {a r' z l u b e tol : ℝ} {positive : Bool} {g stride m : ℕ}
    (grid : GridScale a S tol g stride m) (acc : GridAccuracy a S tol e g stride m)
    (hu : r' < 1) (pa : 0 < a) (ps : 0 < S) (es : S = 2 * (1 - r') / a ^ 2)
    (eh : η = 10 * (S + 1) / m)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (hx : 1 ≤ x) (pp : 0 < p) (pb : 0 < B)
    (cs : σ ∈ Ioc 0 b) (cb : b ∈ Ioc 0 e) (time : τ ∈ Ioc 0 (e / (m * a)))
    (step : x ^ 12 / (m * a) ∈ Ioc 0 (x ^ 12))
    (sec : ClockSection P δ p x a r' σ B (x ^ 12 / (m * a)) b positive .horizontal z l u)
    (sep : 2 * (q * (1 / x ^ 6)) < p)
    (budget : RunBudget f R p q S σ η)
    (band : RunBand f R false p q z l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12))
    {t : ℝ} (single : SingleHigh P.pinwheelCompletion δ t p)
    (flux : (∫⁻ y, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) y) ≤ ENNReal.ofReal (η * x ^ 24))
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (angle : (1 - cos p) * (x ^ 12 / (m * a)) ≤ (1 / m) * (1 + 1 / m))
    (large : 3 * (g * (stride / (m : ℝ))) / (tol * S * a) ≤ x)
    (big : 8 * ((2 * g * stride + 1 : ℕ) : ℝ) / η ≤ x) :
    MeshAvailable f R p q a S η τ B z l u b positive g stride m := by
  subst η S
  have pm := grid.period
  have pk := grid.stride
  have pg := grid.blocks
  have px := zero_lt_one.trans_le hx
  have eq : x ^ 12 / (m * a) * (a / x ^ 12) = 1 / m := by field_simp
  have scales := grid.variation pa ps hx acc cb.2 time pp tilt angle
  have cover := grid.coverage pa ps hx acc cs.2 cb.2 sec.2.2.1.2.2.2.2.2.1 large
  have pt := time.1
  have lu := sub_pos.mpr sec.2.2.1.2.2.1
  have pe := cb.1
  intro side ok extra
  exact band.mesh budget sec (by
    intro s' F start
    exact sec.block_starts hl hp cap pa hu hx grid acc cs.2 cb step eq big F start)
    hl hp cap sep ps.le
    (by positivity) (by positivity) pp (by positivity) single (by positivity) flux side pg
    pk step.1 eq pe.le (by positivity) (by positivity) (by positivity) extra
    (by positivity) le_rfl cover scales

end SquarePacking.WastedSpace.SharpWaste.Gap
