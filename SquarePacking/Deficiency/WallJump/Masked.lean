module

public import SquarePacking.Deficiency.WallJump.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Payment by the physical response and the translation errors

Use the masked potential at both ends. At the shifted point the
masked value can only reduce the excess over the true magnitude. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallJump

open WastedSpace.SharpWaste

open Spans PhysicalWindows WallReturn

variable {ι : Type} {tile : ι → UnitSquare} {δ l r : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c H cap b rate p u : ℝ}
    {f g : Point → ℝ} {w : Point → ℝ≥0∞} {S : Set ℝ} {R : Set Point}

open Charging

theorem masked_bill {α : Type} [Countable α] {T : α → Tube tile δ}
    {U : ℝ} {weight : ℝ → ℝ} {B ξ k M : ℝ}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (link : ∀ i, (T i).d = d → (T i).F.position = (F d).position)
    (n : ℕ) (pn : 0 < n) (h y t a c : ℝ)
    (span : ∀ z ∈ heights a c |h| n, z ∈ Icc l r ∧ z + |h| ∈ Icc l r)
    (mw : Measurable w) {D : ℝ} (nd : 0 ≤ D) :
    let q := magnitude tile δ d
    let P := endpoint tile δ (fun x => weight (x / U)) U (U - 12) (∫ x, weight x) ξ k M cap d
    let f := masked T l r U d P
    let J := heights a c |h| n
    let v := response T (shortFamily F weight U |h| B ξ k) l r U M cap d
    Measurable P → (∀ z, P z ∈ Icc 0 cap) → (∫⁻ z, ENNReal.ofReal (P z)) ≠ ∞ →
    (∫⁻ z, bill F d f q w h y t a c D z) ≤
      (ENNReal.ofReal (1 / 4) * (2 * ∫⁻ z in Icc y t ×ˢ J, v z) +
        ENNReal.ofReal (3 / 2) * fee F d |h| (2 * δ) cap J +
        (∫⁻ z, ENNReal.ofReal (P z)) / (2 * n)) +
      (((∫⁻ z, up q P z) + ENNReal.ofReal cap * flux F d h) +
        (ENNReal.ofReal (2 * (2 * δ * |h|)) + ENNReal.ofReal (2 * D)) * ∫⁻ z, w z) := by
  intro q P f J v mP range fin
  have mf : Measurable f := mP.indicator (free_measurable T l r U d)
  have small (z) : f z ≤ P z := by
    by_cases m : free T l r U d z
    · exact (indicator_of_mem m _).le
    rw [show f z = 0 from indicator_of_notMem m _]
    exact (range z).1
  have excess : (∫⁻ z, up q f z) ≤ ∫⁻ z, up q P z := by
    apply lintegral_mono
    intro z
    unfold WallReturn.up
    have := small z
    gcongr
  obtain ⟨_,_,flow⟩ := packing_flow
  have mq : Measurable q := ((field_regular hd hp hs).1.comp d.physical.continuous).norm.measurable
  have cost := bill_total (F := F) (flow _ hd hp hs d).1 hp mf mq mw
    (fun z => (small z).trans (range z).2) (fun z => norm_nonneg _)
    ((range 0).1.trans (range 0).2) nd h y t a c
  have pay := physical (B := B) (w := weight) (ξ := ξ) (M := M) (b := k) (cap := cap)
    (U := U) (r := r) hd hp hs link n pn h y t a c span mP range fin
  exact cost.trans (add_le_add pay (add_le_add (add_le_add excess le_rfl) le_rfl))

end SquarePacking.Deficiency.WallJump
