module

public import SquarePacking.Deficiency.WallShift.Comparison
public import SquarePacking.Deficiency.WallShift.Modulo
public import SquarePacking.Deficiency.WallEndpoints.LabelScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a sampled phase ratio to a real gain difference

Use the entry budget and strip membership supplied by the wall samples.
All the local phase data still needed from the two sampled columns occur
in a single mean deviation integral. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows Filter
open WallEndpoints (left right horizon label_scales)

/-- Choose the displacement according to the sign of the difference
of the endpoint slopes. A single formula works for both orders. -/
def shift (Δ lam d : ℝ) := if 0 ≤ Δ then lam / d else -(lam / d)

theorem signed_step {d lam : ℝ} (pd : 0 < d) (nl : 0 ≤ lam) (Δ : ℝ) :
    |shift Δ lam d| = lam / d ∧ Δ * d * shift Δ lam d = |Δ| * lam := by
  have nn := div_nonneg nl pd.le
  unfold shift
  split
  · rename_i h
    rw [abs_of_nonneg nn, abs_of_nonneg h]
    exact ⟨rfl, by field_simp⟩
  rename_i h
  rw [abs_neg, abs_of_nonneg nn, abs_of_neg (lt_of_not_ge h)]
  exact ⟨rfl, by field_simp⟩

/-- The modulo-one error on the kept heights. The two boundary strips
are charged even if the interval is shorter than a full window. The
local deviation remains on the entire height interval. -/
theorem gain_shift (K D : ℝ) :
    ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let u := E ^ (-1 / 6 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L →
    let tile := P.pinwheelCompletion
    let l := left e
    let r := right L e
    ∀ {d : TransportDirection} {W U Y α J A ρ ξ b γ : ℝ} {I : Finset ℤ}
      {V : ↥I → Tube tile δ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D b γ I V →
      ∀ {G : Set ℝ} {cost : ℝ → ℝ} {y t : ℝ},
      EntryBudget tile δ d F r cost →
      y ∈ Icc (-10) (L + 10) → t ∈ Icc (-10) (L + 10) → y ≤ t →
      (∀ z ∈ G, Safe F cost y (1 / e ^ 2) u (1 / e ^ 2 * u) z) →
      (∀ z ∈ G, ∃ i : ↥I, ∀ x, move F y x z ∈ strip (V i) x) →
      ∀ {lam : ℝ}, 0 ≤ lam → lam < 2 → ∀ (Δ : ℝ),
      let h := shift Δ lam (e ^ 2)
      let Q := gain F y t
      let ζ := ratio F y t
      ∀ {a c : ℝ} {S : Set ℝ}, MeasurableSet S → S ⊆ Icc a c →
      (∀ z ∈ S, z ∈ G ∧ z + h ∈ G) →
      (∫⁻ z in S, ENNReal.ofReal (4 * integerDistance (Q (z + h) - Q z - |Δ| * lam))) ≤
        ENNReal.ofReal (4 * u) * volume S +
          (ENNReal.ofReal (4 / (2 - lam)) *
            (∫⁻ z in Icc a c, meanDeviation ζ (Δ * e ^ 2) (e ^ 2) z) +
            ENNReal.ofReal (4 / e ^ 2)) := by
  obtain ⟨_, _, flow⟩ := packing_flow
  filter_upwards [real_grid K D, label_scales zero_lt_one 1 1] with E scalar size
  intro δ u e β n L P hl tile l r d W U Y α J A ρ ξ b γ I V F grid G cost y t
    budget hy ht order safe follow lam nl small Δ h Q ζ a c S ms inside keep
  obtain ⟨_, hp, hs, pu, _, _, cut, _, pe, _⟩ := size
  have hd := P.pinwheelCompletion_disjoint hl hl
  have sh : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at hs
    unfold slopeCutoffAngle at hs
    linarith [Real.pi_pos]
  have hv := (flow _ hd hp sh d).1
  have sub := (horizon hl e).2.2.2.2
  have phase (z) (hz : z ∈ G) : ‖ζ z - gridPhase (-Q z)‖ ≤ 2 * u := by
    refine ratio_gain (F := F) hd hp hs budget (sub hy) (sub ht) order (safe z hz) cut ?_
    obtain ⟨i, hi⟩ := follow z hz
    intro x hx
    exact scalar (P := P) hl (d := d) (F := F) grid i x (Icc_subset_Icc (sub hy).1 (sub ht).2 hx) _
      (Ioo_subset_Icc_self (hi x))
  have pd : 0 < e ^ 2 := by positivity
  obtain ⟨step, target⟩ := signed_step pd nl Δ
  exact modulo_shift (ζ := ζ) (Q := Q) (h := h) (s := Δ * e ^ 2) (p := |Δ| * lam)
    (ratio_measurable (F := F) hd hv y t) (fun z => (ratio_unit F y t z).le)
    pu.le pd step small target ms inside (fun z hz => phase z (keep z hz).1)
    (fun z hz => phase _ (keep z hz).2)

end SquarePacking.Deficiency.WallShift
