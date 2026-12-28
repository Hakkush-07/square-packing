module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CellVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging both spans of a single retained path
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {μ d q ε : ℝ}
variable {p b y u B τ : ℝ} {W T : Set ℝ}

def cutStrip (P : Packing (Fin n) L L) (d : TransportDirection) (p y B : ℝ) :=
  {z : Point | high P d p z = 1 ∧ |z.2 - y| ≤ B}

theorem strip_measurable (P : Packing (Fin n) L L) (d : TransportDirection) (p y B : ℝ) :
    MeasurableSet (cutStrip P d p y B) :=
  (measurableSet_eq_fun (high_measurable P d p) measurable_const).inter
    (measurableSet_le (measurable_snd.sub_const y).norm measurable_const)

theorem strip_cost {a : ℝ} {d : TransportDirection}
    (pp : 0 < p) (large : √(2 * a) / 2 / x ^ 6 ≤ p)
    (small : SmallBuffer P x a ε B (across d) y) :
    volume (cutStrip P d p y (B * x ^ 12)) ≤ ENNReal.ofReal (ε * x ^ 36) := by
  let S := material P (√(2 * a) / 2 / x ^ 6) ∩
    {z : Point | |transverse (across d) z - y| ≤ B * x ^ 12}
  have sub : cutStrip P d p y (B * x ^ 12) ⊆ d.physical ⁻¹' S := by
    rintro z ⟨hit,near⟩
    obtain ⟨_,i,hi,eq⟩ := high_mem pp hit
    refine ⟨⟨i,large.trans_eq eq.symm,(P.tile i).openTile_subset_closedTile hi⟩,?_⟩
    cases d <;> exact near
  exact (measure_mono sub).trans ((d.volume_preimage_physical S).trans_le small)

/-- A successful leaf pays for both spans, and pays for a third
excursion if the observations fail to be two intervals. -/
theorem Follows.excursions
    (ok : Follows f R j p b μ y u T W (cutStrip P (axis j) p y B))
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (start : s ≤ -5) (stop : L + 5 ≤ r) (adj : ∀ i, Adjusted (windows f i) (R i))
    (nm : 0 ≤ μ) (nb : 0 ≤ b) (sep : 2 * b < p) (nt : 0 ≤ τ) (st : τ < 2 * B)
    (room : Icc (y - B) (y + B) ⊆ Icc 0 L)
    (inside : ∀ t ∈ Icc 0 L, move (f j).flow y t u ∈ Icc 0 L)
    (mw : MeasurableSet W) (cw : volume W ≤ ENNReal.ofReal τ)
    (wide : ∀ right, τ < spanWidth P (axis j) (f j).flow p y right u) :
    let cost := highCharge f R j μ ((f j).flow.label (u,y))
    ENNReal.ofReal (4 * (p - 2 * b)) ≤ cost ∧
    (cost < ENNReal.ofReal (6 * (p - 2 * b)) →
      TwoIntervals L y B W (fun t => high P (axis j) p (move (f j).flow y t u, t))) := by
  have pp : 0 < p := by linarith
  let z := fun t => (move (f j).flow y t u, t)
  let g := fun t => high P (axis j) p (z t)
  have seen : ∀ right, ∃ t ∈ spanInterval L y right, t ∈ Icc 0 L ∧ t ∉ W ∧ g t = 1 := by
    intro right
    obtain ⟨t,ht,o,hit⟩ := visit nt mw cw right (wide right)
    exact ⟨t,ht,(high_mem pp hit).1.2,o,hit⟩
  obtain ⟨t,_,ht,o,hit⟩ := seen true
  have first : truncate p b (longReading f R j μ (z t)) = g t :=
    (ok t ht o ⟨inside _ ht,ht⟩).1.1.1
  obtain ⟨v,lo,hi,paid,trace⟩ := cell_record hl hp hs start stop adj nm nb sep (first.trans hit)
  have exact' (a) (ha : a ∈ Icc 0 L) (out : a ∉ W) :
      (g a = 0 ∨ g a = 1) ∧ v a = (p - 2 * b) * g a ∧ (g a = 1 → B < |a - y|) := by
    have h := ok a ha out ⟨inside _ ha,ha⟩
    refine ⟨?_,(trace a ha).trans (congrArg ((p - 2 * b) * ·) h.1.1.1),?_⟩
    · unfold g high highBit; split <;> simp
    exact fun e => lt_of_not_ge fun m => h.2 ⟨e,m⟩
  obtain ⟨fee,h⟩ := observed_intervals (sub_nonneg.mpr sep.le) room cw nt st lo hi exact' seen
  exact ⟨fee.trans paid,fun he => h (lt_of_le_of_lt paid he)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
