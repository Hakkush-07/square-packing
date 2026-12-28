module

public import SquarePacking.WastedSpace.Transition.TrimField
import Mathlib.Tactic.Linarith

/-! # Physical density using just the piece bounds -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging

/-- The signed return estimate only needs the cap on each piece.
This form allows us to use the actual measure of the cut signal. -/
theorem density_of_pieces {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection)
    {ι : Type} [Fintype ι] {T : ι → Tube P.pinwheelCompletion δ} {U : ι → Work}
    {long : ι → Bool} {k e ρ η κ Z D r var size h : ℝ} {μ : ι → Measure ℝ}
    (ready : ∀ i, ∃ b a, (T i).Ready (U i) ρ η κ b a)
    (fin : ∀ i, (T i).total (U i) ≠ ∞) (nk : 0 ≤ k) (ne : 0 < e)
    (pieces : Pieces (shortSet T long d) T U d (2 * k * e))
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
  have signal : Measurable (magnitude P.pinwheelCompletion δ d) :=
    ((field_regular hd hp hs).1.comp d.physical.continuous).norm.measurable
  have rate : Measurable (maskRate r w) := measurable_const.mul mw
  have key := pieces.opposite cv (by positivity) (flow_speed hd hp hs d) gate
    measurableSet_Ioo out sign.pos sign.neg sign.disjoint rate
    (by positivity) bound (fun i _ => law i) (fun i _ => selected_finite ready fin law i) h
  rw [short_mass] at key
  have bill := (add_le_add (pieces.tested_le (F := G) cv gate.toCut sign.pos h)
    (pieces.tested_le (F := G) cv gate.toCut sign.neg (-h))).trans key
  have a := bill.trans (mul_le_mul_right (add_le_add le_rfl (residual_price sign cf)) _)
  exact paid_drops hor vert (by positivity) (flow_speed hd hp hs d) cv pieces.measurable
    signal me mq gate.toCut sign.pos.toCut sign.neg.toCut
    (fun t x => (pieces.field_cap (by positivity) t x).2) (fun z => norm_nonneg _)
    nd ce le cq cf a

theorem transfer_trim {ι α : Type} [Fintype α] {tile : ι → UnitSquare} {δ K μ : ℝ}
    {T : α → Tube tile δ} {U : α → Work} {long : α → Bool} {d : TransportDirection}
    (nm : 0 ≤ μ) (p : Pieces (shortSet T long d) T U d K) (nk : 0 ≤ K)
    {n : ℕ} {L M e a k t : ℝ} {P : Packing (Fin n) L L} {E : Point → ℝ≥0∞}
    (low : ∀ z : Point, above (comparisonField T U long d)
      (magnitude P.pinwheelCompletion δ d) z.2 z.1 ≤ E z)
    (high : HighBound P d δ M e a k t (comparisonField T U long d) E) :
    (∀ z : Point, above (comparisonField (trimmed T long μ) U long d)
      (magnitude P.pinwheelCompletion δ d) z.2 z.1 ≤ E z) ∧
    HighBound P d δ M e a k (max t 0 + μ) (comparisonField (trimmed T long μ) U long d) E := by
  constructor
  · intro z
    apply le_trans _ (low z)
    unfold above
    rw [trimmed_field nm p z]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
      (max_le (sub_le_self _ nm) (p.field_cap nk z.2 z.1).1) _)
  intro z hz
  rw [trimmed_field nm p z]
  have eq : ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  rw [ENNReal.ofReal_add (le_max_right ..) nm, eq, ← add_assoc]
  apply le_trans _ (add_le_add (high z hz) le_rfl)
  apply le_trans _ (ENNReal.ofReal_add_le ..)
  apply ENNReal.ofReal_le_ofReal
  unfold cut
  linarith only [le_max_left (comparisonField T U long d z.2 z.1 - μ) 0]

end SquarePacking.WastedSpace.Transition
