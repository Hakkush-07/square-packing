module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeasuredHistory
public import SquarePacking.WastedSpace.SharpWaste.Gap.ExpansionBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform availability of a mesh with raw history and local spacing -/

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

/-- An arbitrary additional test and a bad set of entering labels can
be supplied after the matched fields have been chosen. -/
def HistoryAvailable (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (p q a S η τ B y l u e radius err : ℝ) (positive : Bool)
    (g stride d : ℕ) :=
  let m := stride * d
  let w := x ^ 12 / (m * a)
  let H := η * x ^ 24
  let len := g * (stride / (m : ℝ))
  ∃ Q bit, CleanBits P .vertical p Q bit ∧
    ∀ side : Bool, ∀ U : Set ℝ, MeasurableSet U → ∀ width > (0 : ℝ),
    ENNReal.ofReal (2 * (2 * (radius * x ^ 12))) * volume U ≤
      ENNReal.ofReal width * ENNReal.ofReal (H / 4) →
    ∀ ok : ℝ → Prop, OffLines (H / 4) ok →
    ∃ mesh : BandMesh f R false side p q y l u (B * x ^ 12) H (τ * x ^ 12) (2 * len)
      η S η H g stride m (clockShift .horizontal side positive w) e (a / x ^ 12) len H
      (fun z => HistoryTest f y (τ * x ^ 12) (radius * x ^ 12) (1 / x ^ 2)
        (x ^ 11) width U Q z ∧ ok z),
      mesh.history ≤ ENNReal.ofReal (err * x ^ 36) ∧
      mesh.cutLoss ≤ ENNReal.ofReal (err * x ^ 24) ∧
      mesh.blockHistory ≤ ENNReal.ofReal (2 * err * x ^ 36) ∧
      ENNReal.ofReal (1 - cos p) * mesh.expanding ≤
        ENNReal.ofReal (unionPrice a S len err * x ^ 24)

theorem MeshAvailable.history {cost : ℝ → ℝ} {E err : ℝ}
    (mesh : MeshAvailable f R p q a S η τ B y l u e positive g stride (stride * d))
    (pair : TransversePair (f true).flow (f false).flow)
    (budget : EntryBudget P.pinwheelCompletion δ .horizontal (f false).flow r cost)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r) (hx : 2 ≤ x)
    (pa : 0 < a) (pk : 0 < stride) (pd : 0 < d) (pn : 0 < η) (na : 0 ≤ A')
    (time : τ ∈ Ioc 0 (1 / ((stride * d : ℕ) * a))) (wide : 2 * (d * a) ≤ x)
    (fine : 1 ≤ d * a) (radius : 1 ≤ R')
    (clean : CleanBits P .vertical p Q bit)
    (area : volume Q ≤ ENNReal.ofReal (A' * x ^ 24))
    (mass : (∫ z, cost z) ≤ E * x ^ 18) (ne : 0 ≤ E)
    (flux : (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (x ^ 24))
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 1 / x ^ 2)
    (ps : 0 < S) (pp : 0 < p) (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (unit : g / (d : ℝ) ≤ 1) (tiny : 1 / (d : ℝ) ≤ (g / (d : ℝ)) ^ 3)
    (half : 1 / (d : ℝ) ≤ 1 / 2)
    (pg : 0 < g) (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) (nonneg : 0 ≤ err)
    (cheap : 24 * g * (∫⁻ t, lineFlux (TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (err * x ^ 24))
    (large : 2 * testScale E A' τ R' / η ≤ x)
    (small : historyFactor A' S / (d * a) ≤ err) :
    HistoryAvailable f R p q a S η τ B y l u e R' err positive g stride d := by
  have one : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le one
  have pr := zero_lt_one.trans_le radius
  have pt := time.1
  have sq : (1 / x ^ 2) ^ 2 ≤ 1 / 2 := by
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by norm_num) (hx.trans (le_self_pow₀ one (by decide)))
  have price : x ^ 11 ≤ R' * x ^ 12 :=
    (pow_le_pow_right₀ one (by decide : 11 ≤ 12)).trans
      (le_mul_of_one_le_left (by positivity) radius)
  refine ⟨Q,bit,clean,?_⟩
  intro side U mu width pw labels ok other
  have tests := history_tests pair budget hy board mass clean.measurable
    (by positivity) area (mul_pos pt (pow_pos px 12)) (by positivity) (by positivity)
    price (by positivity) slow sq (by positivity) pw mu labels
  have all := tests.extend other (by unfold observationCost; positivity) (by positivity)
    (observation_scale one ne na pt pn large)
  obtain ⟨sample⟩ := mesh side _ all
  have step := tick_length (side := side) (positive := positive) px pa pk pd rfl
  have sz : x ^ 12 / (d * a) ≤ R' * x ^ 12 :=
    (div_le_self (by positivity) fine).trans (le_mul_of_one_le_left (by positivity) radius)
  have raw := (measured_history rfl sample pair clean board one pa pk pd na pt.le time.2 wide
    step (step.trans_le sz) area flux (width := width) (U := U) (fun _ hz => hz.1)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small (pow_nonneg px.le 36)))
  have moved := sample.transferred pair pg hl hp hs hy board one (step.trans_le sz)
    (step.trans_le (div_le_self (by positivity) fine)) nonneg (U := U) (width := width)
    (speed := 1 / x ^ 2) (fun _ hz => hz.1.2) cheap raw
  have frac : (stride : ℝ) / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have len : (g : ℝ) * (stride / ((stride * d : ℕ) : ℝ)) = g / (d : ℝ) := by
    rw [frac,mul_one_div]
  refine ⟨sample,raw,moved.1,moved.2,?_⟩
  exact sample.expansion_budget pair pg hy board (step.trans_le sz)
    (speed := 1 / x ^ 2) (U := U) (width := width) (fun _ hz => hz.1.2)
    px pa ps pp tilt nonneg pd wide step frac rfl len (len.trans_le unit)
    (by rw [len]; exact tiny) half cheap moved.2

end SquarePacking.WastedSpace.SharpWaste.Gap
