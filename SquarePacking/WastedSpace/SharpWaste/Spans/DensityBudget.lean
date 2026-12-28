module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JumpIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The total return cost of the physical endpoint density

Apply the signed return before pulling back along either sign.
The rate and area terms are kept in different units.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

def fluxFactor : ℝ := Classical.choose total_flux

theorem fluxFactor_pos : 0 < fluxFactor := (Classical.choose_spec total_flux).1

def ratePrice (Z K δ waste var size : ℝ) :=
  4 * (ENNReal.ofReal Z * ENNReal.ofReal var +
    ENNReal.ofReal K * ENNReal.ofReal (fluxFactor * waste) +
    ENNReal.ofReal K * ENNReal.ofReal (2 * δ * 2) * ENNReal.ofReal size)

def densityPrice (Z K δ waste var size p D : ℝ) (area N : ℝ≥0∞) :=
  ENNReal.ofReal p * (N + ratePrice Z K δ waste var size) +
    4 * endpointPrice area (ENNReal.ofReal (lineFactor * waste))
      (ENNReal.ofReal (fluxFactor * waste)) K (2 * δ) D p

theorem residual_price {v : Point → ℝ} {u w : ℝ → ℝ} {Z K δ waste r var size : ℝ}
    (sign : SignMasks u w r size var)
    (flux : (∫⁻ t, lineFlux v t) ≤ ENNReal.ofReal (fluxFactor * waste)) :
    residual Z K (2 * δ) v (mask r u) (mask r (-u)) (maskRate r w) ≤
      ratePrice Z K δ waste var size := by
  let e := ENNReal.ofReal Z * ENNReal.ofReal var +
    ENNReal.ofReal K * ENNReal.ofReal (fluxFactor * waste) +
    ENNReal.ofReal K * ENNReal.ofReal (2 * δ * 2) * ENNReal.ofReal size
  have a (ψ) (h : mass ψ ≤ ENNReal.ofReal size) :
      tail Z K (2 * δ) v ψ (maskRate r w) ≤ e := by
    unfold tail e
    have b := sign.variation
    gcongr
  have l := a _ sign.positive
  have t := a _ sign.negative
  apply (add_le_add (add_le_add l l) (add_le_add t t)).trans_eq
  change e + e + (e + e) = 4 * e
  ring

theorem density_budget {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection)
    {ι : Type} [Fintype ι] {T : ι → Tube P.pinwheelCompletion δ} {U : ι → Work}
    {long : ι → Bool} {m ε W k e ρ η κ Z D r var size h : ℝ} {μ : ι → Measure ℝ}
    (dis : Parallel T) (ready : ∀ i, ∃ b a, (T i).Ready (U i) ρ η κ b a)
    (fin : ∀ i, (T i).total (U i) ≠ ∞) (nk : 0 ≤ k) (ne : 0 < e)
    (sel : Selection T U long L m ε W k e)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (bound : SectionBound (shortSet T long d) T U Z)
    {χ u w : ℝ → ℝ} {l b : ℝ}
    (gate : Gate χ) (out : ∀ x ∉ Ioo l b, χ x = 0)
    (sign : SignMasks u w r size var) (mw : Measurable w) (nd : 0 ≤ D)
    {E : Point → ℝ≥0∞} {area : ℝ≥0∞} (me : Measurable E) (ce : (∫⁻ z, E z) ≤ area)
    (le : ∀ z : Point, above (comparisonField T U long d)
      (magnitude P.pinwheelCompletion δ d) z.2 z.1 ≤ E z) :
    ∃ F : Point → ℝ≥0∞, Measurable F ∧
      (∫⁻ z, F z) ≤ densityPrice Z (2 * k * e) δ P.waste var size |h| D area
        (returnOn T U long μ d l b) ∧
      Pays (magnitude P.pinwheelCompletion δ d) (comparisonField T U long d)
        χ (mask r u) (mask r (-u)) D h E F := by
  obtain ⟨q,mq,cq,hor,vert⟩ := (Classical.choose_spec packing_lines).2 P hl hp hs d
  have cf := (Classical.choose_spec total_flux).2 P hl hp hs d
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨_,_,flow⟩ := packing_flow
  obtain ⟨cv,_,existsG⟩ := flow _ hd hp hs d
  obtain ⟨G⟩ := existsG 0
  have pieces := short_pieces dis ready hd hp hs nk ne sel d
  have signal : Measurable (magnitude P.pinwheelCompletion δ d) :=
    ((field_regular hd hp hs).1.comp d.physical.continuous).norm.measurable
  have rate : Measurable (maskRate r w) := measurable_const.mul mw
  have bill := signed_return dis ready fin hd hp hs nk ne sel law bound G gate
    measurableSet_Ioo out sign.pos sign.neg sign.disjoint rate h
  have a := bill.trans (mul_le_mul_right (add_le_add le_rfl (residual_price sign cf)) _)
  exact paid_drops hor vert (by positivity) (flow_speed hd hp hs d) cv pieces.measurable
    signal me mq gate.toCut sign.pos.toCut sign.neg.toCut
    (fun t x => (pieces.field_cap (by positivity) t x).2) (fun z => norm_nonneg _)
    nd ce le cq cf a

end SquarePacking.WastedSpace.SharpWaste.Spans
