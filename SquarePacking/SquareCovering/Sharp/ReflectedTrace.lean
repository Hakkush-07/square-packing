module

public import SquarePacking.SquareCovering.Sharp.ReflectedCover
public import SquarePacking.SquareCovering.Sharp.Exterior
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all SquarePacking.Geometry.RealExteriorGrid

/-! # Reflection of the full phase on interior sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste


variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s : ℝ}

theorem exterior_miss {p : Point} (hx : p.1 ∈ Ioo 0 L) (hy : p.2 ∈ Ioo 0 L)
    (q : ExteriorQuadrant) (z : ℕ × ℕ) : p ∉ (q.cell L L z).closedTile := by
  intro h
  have m := q.closedTile_subset_region L L z h
  cases q <;> simp [ExteriorQuadrant.region,ExteriorQuadrant.anchor,ExteriorQuadrant.ray,
    ExteriorQuadrant.positiveAxes] at m <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem reflect_phase {p : Point} (hx : p.1 ∈ Ioo 0 L) (hy : p.2 ∈ Ioo 0 L)
    (low : ∀ i, p ∈ (t i).closedTile → (t i).inclination < Real.pi / 4) :
    fullPhase .horizontal (complete (reflect t) L) p =
      fullPhase .vertical (complete t L) p := by
  unfold fullPhase
  congr 1
  refine tsum_congr fun i => ?_
  rcases i with i|⟨q,z⟩
  · by_cases h : p ∈ (t i).closedTile
    · have same : TransportDirection.horizontal.sectionTile (t i).swapAxes =
          TransportDirection.vertical.sectionTile (t i) := by
        simp only [TransportDirection.sectionTile,UnitSquare.canonical,reflect_small _ (low i h)]
        simp [UnitSquare.swapAxes]
      change ((TransportDirection.horizontal.sectionTile (t i).swapAxes).closedTile.indicator
        (Rigidity.Current.jump (TransportDirection.horizontal.sectionTile (t i).swapAxes)) p) = _
      rw [same]
      rfl
    · rw [indicator_of_notMem, indicator_of_notMem]
      · rw [TransportDirection.closedTile_sectionTile]; exact h
      · rw [TransportDirection.closedTile_sectionTile]
        change p.swap ∉ (t i).swapAxes.closedTile
        simpa using h
  · rw [indicator_of_notMem,indicator_of_notMem]
    · rw [TransportDirection.closedTile_sectionTile]
      exact exterior_miss hx hy q z
    · rw [TransportDirection.closedTile_sectionTile]
      exact exterior_miss (p := p.swap) hy hx q z

/-- Change the presentation of the velocity without changing any trajectory.
Keeping the position identity generic avoids unfolding both smoothed fields
when the kernel checks the reflected cover. -/
def relabelFlow {b b' : Point → ℝ} (eq : b' = b) (F : TransverseFlow b s) :
    TransverseFlow b' s where
  position := F.position
  initial := F.initial
  velocity v x := by rw [eq]; exact F.velocity v x
  bijective := F.bijective

private theorem relabel_position {b b' : Point → ℝ} (eq : b' = b) (F : TransverseFlow b s) :
    (relabelFlow eq F).position = F.position := rfl

variable {u : Fin n → UnitSquare}

/-- Identical label trajectories in exchanged coordinates. -/
def reflectedFlow (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s) :
    TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed u L δ)) s :=
  relabelFlow (by
    funext p
    simp only [eq, TransportDirection.sectionVelocity, reflect_speed hp hs, Prod.swap_swap]) F

theorem reflected_position (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s) :
    (reflectedFlow eq hp hs F).position = F.position := by
  unfold reflectedFlow
  apply relabel_position

theorem reflected_sections (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s) :
    (reflectedFlow eq hp hs F).sectionEquiv = F.sectionEquiv := by
  funext v
  apply OrderIso.ext
  exact congrFun (reflected_position eq hp hs F) v

theorem reflected_label (eq : u = reflect t) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s)
    (p : Point) : (reflectedFlow eq hp hs F).label p = F.label p := by
  unfold TransverseFlow.label
  rw [reflected_sections]

end SquarePacking.SquareCovering.Sharp
