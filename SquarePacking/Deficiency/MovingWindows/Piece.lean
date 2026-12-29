module

public import SquarePacking.Deficiency.MovingWindows.Smooth
public import SquarePacking.Deficiency.MovingWindows.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching a frozen contact estimate to actual pairs of tiles

Both endpoints use the slope at the upper end. The change of reference
on the lower end has already been included in the interval estimate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B t : ℝ}
  {Q : Tube tile δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

theorem Selected.piece {s : ℝ → ℝ} (T : Selected Q R ρ η B)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    (reg : Z.region Q.d z = Q.region) (cent : Z.centers Q.d z = R.centers)
    (fit : Fits Q R ρ κ B s) (ht : t ∈ R.kept) :
    ∃ (D : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact ι), D.t = t ∧
      D.variation = frozen Q.mean s Q.M Q.floor t ∧ Assigned Z tile Q.d z D K := by
  have m := (included_mem ht).1
  have time := kept_time T ht
  have room := T.room t ⟨by linarith [time.1], by linarith [time.2]⟩
  unfold Tube.width at room
  obtain ⟨u, v, σ, seed, runs⟩ := T.cont t m
  obtain ⟨A, h, p, grids⟩ := runs.grids seed (fun _ => UnitSquare.inclination_nonneg _)
  have sm : 2 * B ≤ 1 / 64 := by linarith [T.tiny, C.bounds.1, C.small, C.narrow]
  obtain ⟨i, j, f, g, P⟩ := grids.pair C.split (by linarith)
    (by linarith [T.tiny, C.bounds.1, C.trim]) T.wide (by linarith)
  have speed (q) := (Q.speed hd hp hs q).trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
  let r := s (t + 1 / 8)
  let D : Piece ℤ η ρ κ :=
    { p := p, q := 1 - p, left := P.spacing.1, right := by linarith [P.spacing.2]
      one := by ring
      rows := P.data C T.tiny hd T.weight
      t := t, m := Q.M, floor := Q.floor, slope := Q.M * r
      profile := fun y => |Q.mean y - r|
      transform := id
      error := endpointError B Q.L δ
      mass := T.weight.pos, nonneg := T.floor, contract := fun _ _ => le_rfl
      lower := P.lower.endpoint (y := t - 1 / 8) (r := r) Q.F speed hd T.weight sm hp.le hs
        T.capped (abs_le.mpr (by constructor <;> linarith))
        (abs_le.mpr (by constructor <;> linarith))
      upper := P.upper.endpoint (y := t + 1 / 8) (r := r) Q.F speed hd T.weight sm hp.le hs
        T.capped (abs_le.mpr (by constructor <;> linarith))
        (abs_le.mpr (by constructor <;> linarith))
      accuracy := paid T hd hp hs C fit ht P }
  refine ⟨D, PairRows.key Q.d f g, rfl, rfl,
    P.assigned C T.tiny hd T.weight rfl rfl rfl rfl ?_⟩
  intro x hx
  have index : x.1 ∈ Finset.Icc i j := (Finset.mem_product.mp hx).1
  have chosen : t ∈ Z.centers Q.d z := by rwa [cent]
  apply slab_use Q.F speed reg chosen ⟨time.1, by linarith [time.2]⟩
  · change |(Q.d.sectionTile (tile (f x.1))).center.2 - (t - 1 / 2)| ≤ _
    rw [level_center]
    exact (P.low _ index).2.trans (by linarith)
  change (Q.d.sectionTile (tile (f x.1))).center.1 ∈ _
  rw [transverse_center]
  have y := P.band.bounds index
  constructor <;> linarith [y.1, y.2, abs_le.mp (P.low _ index).1]

end SquarePacking.Deficiency.MovingWindows
