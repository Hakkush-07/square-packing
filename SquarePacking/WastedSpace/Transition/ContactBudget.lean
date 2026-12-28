module

public import SquarePacking.WastedSpace.Transition.ContactStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The common angular budget after normalization -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging

variable {m γ u M E ε k N c : ℝ}

private theorem allowance {z w : ℝ}
    (pm : 0 < m) (sm : m ≤ 1) (ng : 0 ≤ γ) (pE : 0 < E)
    (budget : z ≤ 2 * w) (nw : 0 ≤ w) (low : w ≤ M * E)
    (err : max (multiplier m γ u - 2) 0 * M + 25 * c * (k / N) ≤ ε) :
    ((1 + γ) / m * (z + u * w) + 25 * k * (c * E) / N) / E ≤ z / E + ε := by
  have factor : 0 ≤ (1 + γ) / m - 1 := sub_nonneg.mpr
    ((le_div_iff₀ pm).mpr (by linarith))
  have bill := mul_le_mul_of_nonneg_left budget factor
  have scaled := mul_le_mul_of_nonneg_left low
    (le_max_right (multiplier m γ u - 2) 0)
  have le := mul_le_mul_of_nonneg_right (le_max_left (multiplier m γ u - 2) 0) nw
  have add := mul_le_mul_of_nonneg_right err pE.le
  have eq : 25 * k * (c * E) / N = 25 * c * (k / N) * E := by ring
  rw [eq,div_le_iff₀ pE,add_mul,div_mul_cancel₀ _ pE.ne']
  unfold multiplier at scaled le add
  linarith only [bill,scaled,le,add]

variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
    {L δ ρ η κ W μ v D e : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {long : α → Bool}

theorem contact_budget (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ready : ∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H)
    (fin : ∀ i, (Q i).total (R i) ≠ ∞) (pay : Charged Q R u v)
    (nu : 0 ≤ u) (sm : m ≤ 1) (nm : 0 ≤ μ) (nk : 0 ≤ k) (pe : 0 < e)
    (pn : 0 < N) (nc : 0 ≤ c) (pE : 0 < E) (low : P.waste ≤ M * E)
    (err : max (multiplier m γ u - 2) 0 * M + 25 * c * (k / N) ≤ ε)
    (sel : Charging.Selection Q R long L m γ W k e)
    (width : ∀ i, ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ D)
    (Y : β → Batch e N) (cost : (∑ j, (Y j).cost) ≤ c * E) (ends : AssignedEnds long Q R Y) :
    let H := trimmed Q long μ
    ∃ ν : α → Measure ℝ,
      (∀ i, TimeMeasure ((H i).value (R i)) (R i).first (R i).last (ν i)) ∧
      six H R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * M + ε) ∧
      ∀ (a : ℝ) (A : Set Point), Quiet P A D μ →
      ∀ full : α → Bool, (∀ i, full i = true → long i = true) →
        (∀ i, full i = true → Far (Q i) a D A) →
        ∃ F : Contacts P a A v,
          normalized E (reducedSix H R long full W μ ν) ≤ F.amount δ / E + ε := by
  intro H
  obtain ⟨ν,law⟩ := trim_laws hl hp ready fin long μ
  have shape (i) : tailProfile (Q i) := by
    cases g : long i
    · exact .inr ⟨_,sel.short i g⟩
    exact .inl ⟨(sel.retained i g).1,(sel.retained i g).2.1⟩
  have charges := end_charges hl hp hs ready nk pe pn sel.short Y cost ends
  have nw := P.waste_nonneg hl hl
  have bound (a : ℝ) (A : Set Point) (quiet : Quiet P A D μ) (full : α → Bool)
      (sub : ∀ i, full i = true → long i = true)
      (far : ∀ i, full i = true → Far (Q i) a D A) :
      ∃ F : Contacts P a A v, reducedSix H R long full W μ ν / ENNReal.ofReal E ≤
        ENNReal.ofReal (F.amount δ / E + ε) := by
    obtain ⟨F,le⟩ := pay nm width shape a A quiet full far
    have nz := (F.bounds hl δ).1
    have nr : 0 ≤ (1 + γ) / m := div_nonneg (by linarith [sel.error]) sel.mass.le
    have mult := mul_le_mul_of_nonneg_left le (bot_le : 0 ≤ ENNReal.ofReal ((1 + γ) / m))
    refine ⟨F,(ENNReal.div_le_div_right ((reduced_bound sel hl hp hs ready nm sub law).trans
      (add_le_add mult charges)) _).trans ?_⟩
    rw [← ENNReal.ofReal_mul nr,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_div_of_pos pE]
    exact ENNReal.ofReal_le_ofReal (allowance sel.mass sm sel.error pE
      (F.bounds hl δ).2 nw low err)
  refine ⟨ν,law,?_,?_⟩
  · obtain ⟨F,le⟩ := bound 0 ∅ (by intro _ _ _ _ _ _ _ _ h; cases h) long
      (fun _ h => h) (by intro _ _ _ _ _ _ h; cases h.1)
    rw [six_eq]
    exact le.trans (ENNReal.ofReal_le_ofReal (add_le_add_left
      ((div_le_iff₀ pE).mpr (by linarith [(F.bounds hl δ).2])) _))
  intro a A quiet full sub far
  obtain ⟨F,le⟩ := bound a A quiet full sub far
  have nM : 0 ≤ M := nonneg_of_mul_nonneg_left (nw.trans low) pE
  have ne : 0 ≤ ε := le_trans (by positivity) err
  have nz := (F.bounds hl δ).1
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal (by positivity)] at real
  exact ⟨F,real⟩

end SquarePacking.WastedSpace.Transition
