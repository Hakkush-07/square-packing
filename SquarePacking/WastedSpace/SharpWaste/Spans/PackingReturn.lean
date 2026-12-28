module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both signs of the return inequality on a packing

The two high-point charges have separate endpoint errors. Their
joint leading term is one copy of the physical comparison measure
on the chosen span. The factor two on the left is essential.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

theorem packing_return :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
    ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
    let v := d.sectionVelocity (capVelocity P.pinwheelCompletion δ)
    let q := magnitude P.pinwheelCompletion δ d
    (∫⁻ t, lineFlux v t) ≤ ENNReal.ofReal (B * P.waste) ∧
    ∃ w : Point → ℝ≥0∞, (∫⁻ p, w p) ≤ ENNReal.ofReal (C * P.waste) ∧
    ∀ {α : Type*} [Fintype α] {T : α → Tube P.pinwheelCompletion δ} {U : α → Work}
      {long : α → Bool} {m ε W k e ρ η κ Z : ℝ} {μ : α → Measure ℝ},
    Parallel T → (∀ i, ∃ b a, (T i).Ready (U i) ρ η κ b a) →
    (∀ i, (T i).total (U i) ≠ ∞) → 0 ≤ k → 0 < e → Selection T U long L m ε W k e →
    (∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i)) →
    SectionBound (shortSet T long d) T U Z →
    let V := comparisonField T U long d
    let K := 2 * k * e
    ∀ {χ ψ φ g : ℝ → ℝ} {I : Set ℝ} {D h : ℝ} {H J H' J' : ℝ → ℝ → ℝ≥0∞},
    Gate χ → MeasurableSet I → (∀ x ∉ I, χ x = 0) →
    Mask ψ g → Mask φ g → (∀ t, ψ t + φ t ≤ 1) → Measurable g → 0 ≤ D →
    Pairs q V χ ψ h D H J → Pairs q V χ φ (-h) D H' J' →
    Measurable (Function.uncurry J) → Measurable (Function.uncurry J') →
    2 * (bulk H + bulk H') ≤ ENNReal.ofReal |h| *
      (movingMeasure T U long μ d (zone d I) + residual Z K (2*δ) v ψ φ g) +
      2 * (pairError V q v J w K (2*δ) D h + pairError V q v J' w K (2*δ) D (-h)) := by
  obtain ⟨C,hc,lines⟩ := packing_lines
  obtain ⟨B,hb,flux⟩ := total_flux
  obtain ⟨_,_,flow⟩ := packing_flow
  refine ⟨C,B,hc,hb,?_⟩
  intro n L δ P hl hp hs d v q
  obtain ⟨w,mw,bd,hor,vert⟩ := lines P hl hp hs d
  refine ⟨flux P hl hp hs d,w,bd,?_⟩
  intro α _ T U long m ε W k e ρ η κ Z μ dis ready fin nk ne sel law bound V K
    χ ψ φ g I D h H J H' J' c mi supp a b sep mg nd first second mj mj'
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨cv,_,existsG⟩ := flow _ hd hp hs d
  obtain ⟨G⟩ := existsG 0
  have vel := flow_speed hd hp hs d
  have p := short_pieces dis ready hd hp hs nk ne sel d
  have cap (t x) : V t x ≤ K := (p.field_cap (by positivity) t x).2
  have pos (z) : 0 ≤ q z := norm_nonneg _
  have one := first.integrated (G := G) hor vert mw nd (by positivity) vel cv
    p.measurable cap pos c.toCut a.toCut mj
  have two := second.integrated (G := G) hor vert mw nd (by positivity) vel cv
    p.measurable cap pos c.toCut b.toCut mj'
  have both := signed_return dis ready fin hd hp hs nk ne sel law bound G c mi supp a b sep mg h
  rw [mul_add]
  apply (add_le_add one two).trans
  rw [add_add_add_comm,← mul_add]
  exact add_le_add both le_rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
