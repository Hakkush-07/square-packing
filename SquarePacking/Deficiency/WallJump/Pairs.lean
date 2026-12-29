module

public import SquarePacking.Deficiency.WallJump.Exceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # W16 before charging the transverse variation

Integrate the pointwise estimate over exactly the set retained
in the gain inequality. Both signs use the upper tilt as anchor. -/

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

theorem paired
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {cost : ℝ → ℝ} (budget : EntryBudget tile δ d (F d) r cost)
    (hy : y ∈ Icc l r) (ht : t ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    (pp : 0 < p) (near : |h| ≤ p) (ms : MeasurableSet S) (mr : MeasurableSet R)
    (safe : ∀ z ∈ S, Safe (F d) cost y p u (p * u) z ∧ Safe (F d) cost y p u (p * u) (z + h))
    (room : ∀ z ∈ S, ∀ x ∈ Icc y t, move (F d) y x (z + h) ∈ Icc a c)
    {L : ℝ} (span : Icc y t ⊆ Icc (-5) (L + 5)) (nb : 0 ≤ b) (nr : 0 ≤ rate)
    (mf : Measurable f) (mw : Measurable w) :
    let dir := across d
    let q := magnitude tile δ dir
    let Z := flight (F d) y id
    let Z' := flight (F d) y (fun z => z + h)
    Controlled q w → Controlled (q ∘ Prod.swap) (w ∘ Prod.swap) →
    (∀ z ∈ S, ∀ x ∈ Icc y t, q (Z (x, z)) ∈ Icc 0 H ∧ q (Z' (x, z)) ∈ Icc 0 H) →
    (∀ z ∈ S, ∀ x ∈ Icc y t, x ∈ Icc 0 L → (x, z + h) ∉ R →
      2 * b ≤ q (Z' (x, z)) → q (Z' (x, z)) - rate * b ≤ f (Z' (x, z))) →
    pairMass (Icc y t) S (q ∘ Z) (q ∘ Z') (jumpPart b) ≤
      ENNReal.ofReal (1 + 4 * u) *
        (∫⁻ z, bill F dir f q w h y t a c (2 * (p * u)) z) +
      (ENNReal.ofReal rate * pairMass (Icc y t) S (q ∘ Z) (q ∘ Z') Spans.difference +
        ENNReal.ofReal H * (volume R + ENNReal.ofReal 10 * volume S)) := by
  intro dir q Z Z' hor vert top read
  obtain ⟨_,_,flow⟩ := packing_flow
  have hv := (flow _ hd hp hs d).1
  have mg : Measurable q :=
    ((field_regular hd hp hs).1.comp dir.physical.continuous).norm.measurable
  have mx : Measurable Z := flight_measurable hv measurable_id
  have my : Measurable Z' := flight_measurable hv (measurable_id'.add_const h)
  have mb := bill_measurable (F := F) (flow _ hd hp hs dir).1 mf mg mw h y t a c (2 * (p * u))
  have area := pull budget hv hy ht pu su ms (fun z hz => (safe z hz).2) mb
  apply le_trans _ (add_le_add area le_rfl)
  apply integrate (show Measurable (fun z => bill F dir f q w h y t a c (2 * (p * u)) (Z' z))
    from mb.comp my) (mg.comp mx) (mg.comp my) ms mr h span top
  rintro ⟨x,z⟩ hx hz board outside
  have m : Z' (x, z) ∈ Icc y t ×ˢ Icc a c := ⟨hx,room z hz x hx⟩
  have gap : |(Z (x, z)).2 - ((Z' (x, z)).2 + -h)| ≤ 2 * (p * u) := by
    have k := entry_spacing budget hv hy pp (by nlinarith) (safe z hz).1
      (u := z+h) (by simpa using near) x (Icc_subset_Icc hy.1 ht.2 hx)
    rw [add_sub_cancel_left] at k
    change |move (F d) y x z - (move (F d) y x (z+h) + -h)| ≤ _
    rw [← abs_neg,show -(move (F d) y x z - (move (F d) y x (z+h) + -h)) =
      move (F d) y x (z+h) - move (F d) y x z - h by ring]
    exact k
  exact price (F := F) (d := dir) hd hp hs hor vert m gap nb nr (read z hz x hx board outside)

end SquarePacking.Deficiency.WallJump
