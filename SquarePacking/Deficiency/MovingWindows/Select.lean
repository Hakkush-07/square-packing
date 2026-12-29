module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting the work interval before choosing the slope

The only geometric inputs are the width of the window, its tilt at
the anchor and the swept waste. Selection is independent of the
reference used at a particular slab. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

/-- Bounds before detecting any contacts. K and J are absolute constants. -/
structure Small (Q : Tube tile δ) (ρ η K J : ℝ) : Prop extends Q.Basic where
  seed : Q.tilt K < ρ ^ 3 / 1024
  pitch : Q.tilt K / (ρ / 2) < δ
  tiny : 2 * rowError (Q.tilt K) ρ ≤ η / 64
  capped : 2 * rowError (Q.tilt K) ρ ≤ δ
  near : Q.tilt J < δ
  flat : Q.tilt J ≤ η / 64

/-- Detection keeps all slab centers. Only complete slabs of the
adjusted interval are subsequently charged. -/
structure Selected (Q : Tube tile δ) (R : Work) (ρ η B : ℝ) : Prop extends Q.Basic where
  start : Q.l + 1 ≤ R.first
  stop : R.last ≤ Q.r - 2
  orderTime : R.first ≤ R.last
  left : outside R.centers R.first
  right : outside R.centers R.last
  slabs : Slabs (Q.seeds ρ) B R.centers
  cont : ∀ t ∈ R.centers, Q.runs ρ B t
  tiny : 2 * B ≤ η / 64
  capped : 2 * B ≤ δ
  flat : ∀ p ∈ sweptRegion Q.F Q.a Q.b Q.l Q.r, ∀ i,
    p ∈ (Q.d.sectionTile (tile i)).closedTile → (tile i).inclination ≤ η / 64

theorem select :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧
    ∀ {ι : Type} {tile : ι → UnitSquare} {δ ρ η : ℝ},
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → 0 < ρ → ρ ≤ 1 / 10 →
      ∀ (Q : Tube tile δ), Small Q ρ η K J →
      ∀ u v : ℝ, Q.l + 2 ≤ u → u ≤ v → v ≤ Q.r - 3 →
      ∃ R : Work, R.first ∈ Icc (u - 1 / 4) u ∧ R.last ∈ Icc v (v + 1 / 4) ∧
        Selected Q R ρ η (rowError (Q.tilt K) ρ) := by
  obtain ⟨K, hk, detect⟩ := packing_slabs
  obtain ⟨J, hj, angle⟩ := window_tilt
  refine ⟨K, J, hk, hj, ?_⟩
  intro ι tile δ ρ η hd hp hs pr sr Q h u v hu uv hv
  have wide (t) (ht : t ∈ Icc Q.l Q.r) : Q.F.position t Q.a + 12 ≤ Q.F.position t Q.b := by
    have r := h.room t ht
    unfold Tube.width at r
    linarith [h.wide]
  obtain ⟨S, slabs, runs⟩ := detect tile hd hp hs Q.d Q.F h.order h.anchor wide pr sr
    h.seed h.pitch
  obtain ⟨l, hl, r, hr, left, right, _⟩ := slabs.adjust u v
  refine ⟨⟨S, l, r⟩, hl, hr, h.toBasic, ?_, ?_, ?_, left, right, slabs, runs,
    h.tiny, h.capped, ?_⟩
  · change Q.l + 1 ≤ l
    linarith [hl.1]
  · change r ≤ Q.r - 2
    linarith [hr.2]
  · change l ≤ r
    linarith [hl.2, hr.1]
  intro p m i hi
  have tilt := (angle tile hd hp hs Q.d Q.F h.order h.time h.anchor
    (fun t ht => by linarith [wide t ht]) p m).2 i hi
  exact ((min_le_iff.mp tilt).resolve_right h.near.not_ge).trans h.flat

end SquarePacking.Deficiency.MovingWindows
