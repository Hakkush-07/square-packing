module

public import SquarePacking.HypercubePacking.Basic
public import SquarePacking.Piercing.SideThree.Incidences
import SquarePacking.Piercing.SideThree.Orbits.Table
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Realizing the incidence table in the side-three container

Choose the same sequence of parameters for all copies. Containment holds
from a common index onwards. Each point has its own later incidence bound.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree

abbrev Orbits (m : Construction) := (f : Family) → Fin (copies m f) → UnitCube 3

/-- Membership includes the boundaries. Symmetry copies retain their multiplicity. -/
def hits {m : Construction} (q : Orbits m) (p : Point 3) (f : Family) : ℕ := by
  classical exact (Finset.univ.filter fun i => p ∈ (q f i).closedTile).card

/-- The moving cubes fit. At each fixed point their incidence counts
eventually satisfy a row of the paper's table.
The one-prism construction has no copies of the second prism. -/
def OrbitGeometry (m : Construction) : Prop :=
  ∃ q : ℕ → Orbits m, (∀ n f i, (q n f i).closedTile ⊆ container 3 3) ∧
    ∀ p ∈ container 3 3, ∀ᶠ n in atTop, FitsRegion m (hits (q n) p)

open Orbits.Motion

private theorem fits_mono {m : Construction} {N M : Family → ℕ} (h : FitsRegion m M)
    (le : ∀ f, N f ≤ M f) : FitsRegion m N := by
  obtain ⟨r, b, h⟩ := h
  refine ⟨r, fun f => (le f).trans (b f), fun hm hr => ?_⟩
  obtain ⟨x, y, a, c, d, e⟩ := h hm hr
  exact ⟨x, y, a, c, (le _).trans d, (le _).trans e⟩

private theorem inside_box {p : Point 3}
    (h : Box (3 / 2) (p 0 - 3 / 2) (p 1 - 3 / 2) (p 2 - 3 / 2)) :
    p ∈ container 3 3 := by
  simp only [Box, abs_le] at h
  change (∀ i, 0 ≤ p i) ∧ ∀ i, p i ≤ 3
  constructor <;> intro i <;> fin_cases i <;> dsimp <;> linarith

theorem orbitGeometry (m : Construction) : OrbitGeometry m := by
  classical
  choose T model inside count using fun f => attain m f
  choose q eq using fun f t i => (model f t i).realize
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by change 0 < t n; unfold t; positivity⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_all.mpr inside))
  refine ⟨fun n f i => q f (t (n + N)) i, ?_, ?_⟩
  · intro n f i p hp
    exact inside_box (hN _ (Nat.le_add_left N n) f i ((eq f _ i p).mp hp))
  · intro p _
    let x := p 0 - 3 / 2
    let y := p 1 - 3 / 2
    let z := p 2 - 3 / 2
    have all := eventually_all.mpr fun f => count f x y z
    filter_upwards [(ht.comp (tendsto_add_atTop_nat N)).eventually all] with n hn
    apply fits_mono (table m |x| |y| |z|)
    intro f
    simp only [hits, Finset.card_filter, eq]
    simpa only [Prism.hit, Function.comp_apply] using hn f

end SquarePacking.Piercing.SideThree
