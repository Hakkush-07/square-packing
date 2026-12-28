module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Agreement
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.RawError
public import SquarePacking.WastedSpace.SharpWaste.Spans.StripTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binary agreement for the actual restarted windows
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint ThreeAngles

/-- One exceptional set for the actual restarted field. The low
implication needs no flatness. The high implication needs transverse
flatness but no choice of a short window at the point. -/
theorem restarted_agreement :
    ∃ V > (0 : ℝ), ∀ {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
      {P : Packing (Fin n) L L} {j : Bool}
      {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {C F B : ℝ},
    RowPieces f R j → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → 0 ≤ C →
    (∀ i, Adjusted (windows f i) (R i)) →
    (∃ η κ, ∀ i, ∃ b u, (windows f i).Ready (R i) ρ η κ b u) →
    Guaranteed f B → ComparisonBounds (f j) (fun i => R ⟨j,.inr i⟩) C F →
    ∀ {p t b : ℝ}, SingleHigh P.pinwheelCompletion δ t p → 0 < b → 2 * b < p →
    t ≤ b / 4 → 3 * α * (1 / x ^ 6) ≤ p - b / 4 → p + b / 4 ≤ k * (1 / x ^ 6) →
    comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6) ≤ b / 4 →
    ∃ X : Set Point, MeasurableSet X ∧ ENNReal.ofReal (b / 4) * volume X ≤
      highPrice x C B k P.waste + ENNReal.ofReal (V * ((diskArea 200).toReal * P.waste)) ∧
    ∀ z ∉ X, ∀ i, (axis j).physical z ∈ (P.pinwheelCompletion i).closedTile →
      z ∈ Icc 0 L ×ˢ Icc 0 L →
      ((P.pinwheelCompletion i).inclination = p → transverseFlat P (axis j) M (1 / x ^ 6) α z) →
      truncate p b (rowSignal f R j z.2 z.1) =
        if (P.pinwheelCompletion i).inclination = p then 1 else 0 := by
  obtain ⟨V,pv,near⟩ := exists_capField_error
  refine ⟨V,pv,?_⟩
  intro n L x s r δ M α N k K J A ρ ξ D h γ Z P j f R C F B data hl pd hs nc adj ready
    guarantee cmp p t b types pb sep low bottom top slack
  obtain ⟨E,me,ce,up,down⟩ := row_transfer data hl pd nc adj ready guarantee cmp
  let w := fun z => V * wasteAt P.pinwheelCompletion ((axis j).physical z)
  let e := fun z => E z + ENNReal.ofReal (w z)
  let X := {z | ENNReal.ofReal (b / 4) ≤ e z}
  have mw : Measurable w := measurable_const.mul
    ((measurable_wasteAt _).comp (axis j).physical.continuous.measurable)
  have mx : MeasurableSet X := measurableSet_le measurable_const (me.add mw.ennreal_ofReal)
  refine ⟨X,mx,?_,?_⟩
  · rw [← setLIntegral_const]
    apply (setLIntegral_mono' (g := e) mx (fun _ hz => hz)).trans
    apply (setLIntegral_le_lintegral X e).trans
    unfold e
    rw [lintegral_add_left me]
    exact add_le_add ce (ThreeAngles.area_error P hl pv (axis j))
  intro z out i mem board flat
  let g := magnitude P.pinwheelCompletion δ (axis j) z
  let θ := (P.pinwheelCompletion i).inclination
  have ht : θ ≤ δ :=
    (types.2.2 i).elim (fun h => (h.trans types.2.1).trans types.1) (fun h => h.trans_le types.1)
  have er := (abs_norm_sub_norm_le _ _).trans
    (near _ (P.pinwheelCompletion_disjoint hl hl) pd hs i _ mem)
  rw [norm_capVector pd hs,min_eq_left ht] at er
  have h : E z + ENNReal.ofReal (w z) < ENNReal.ofReal (b / 4) := lt_of_not_ge out
  have sm : E z ≤ ENNReal.ofReal (b / 4) := le_trans (le_add_right le_rfl) h.le
  have bnd : |g - θ| ≤ b / 4 := er.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ b / 4)).mp (le_trans (le_add_left le_rfl) h.le))
  split
  next hi =>
    have a : eligible P (axis j) M (1 / x ^ 6) α δ k ∅ z := by
      refine ⟨board,notMem_empty _,flat hi,?_⟩
      change g ∈ Icc _ _
      change θ = p at hi
      constructor <;> linarith [abs_le.mp bnd]
    have test := (down z a).trans (add_le_add sm (ENNReal.ofReal_le_ofReal slack))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at test
    apply truncate_high sep
    change θ = p at hi
    change g - _ ≤ _ at test
    linarith [abs_le.mp bnd]
  next hi =>
    have test : rowSignal f R j z.2 z.1 - g ≤ b / 4 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ b / 4)).mp ((up z).trans sm)
    have tiny : θ ≤ t := (types.2.2 i).resolve_right hi
    exact truncate_low sep (by linarith [abs_le.mp bnd])

end SquarePacking.WastedSpace.SharpWaste.Gap
