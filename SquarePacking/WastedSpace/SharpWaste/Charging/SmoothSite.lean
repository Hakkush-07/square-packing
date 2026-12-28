module

public import SquarePacking.WastedSpace.SharpWaste.Charging.WindowSlabs
public import SquarePacking.WastedSpace.SharpWaste.Charging.GapFamily
public import SquarePacking.WastedSpace.SharpWaste.Charging.SlabEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Which contacts can contribute at a smooth point?

The seed test uses only the centers. At an interior sample
outside the retained slabs, a nearby pair of almost unit pitch
must have very small or very large transverse offset.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

variable {ι : Type*} {v : Point → ℝ} {t₀ a b l r ρ B : ℝ}
  {F : TransverseFlow v t₀} {S : Finset ℝ}

structure SmoothSite (F : TransverseFlow v t₀) (a b l r : ℝ) (S : Finset ℝ) (p : Point) : Prop where
  time : p.2 ∈ Icc (l + 1) (r - 2)
  room : p.1 ∈ Icc (F.position p.2 a + 5) (F.position p.2 b - 5)
  live : outside S p.2

theorem SmoothSite.extreme {X Y : ι → ℝ} {i j : ι} {p : Point}
    (site : SmoothSite F a b l r S p)
    (speed : ∀ q, ‖v q‖ ≤ 1) (slabs : Slabs (heights F X Y a b l r ρ) B S)
    (nearX : |p.1 - X i| ≤ 1) (nearY : |p.2 - Y i - 1 / 2| ≤ 3 / 200)
    (pitch : |Y j - Y i - 1| ≤ 1 / 100) (pr : 0 < ρ) :
    |X j - X i| < ρ ∨ 1 - ρ < |X j - X i| := by
  by_contra! off
  let t := (Y i + Y j) / 2
  have nt : |p.2 - t| ≤ 1 / 50 := by
    unfold t
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp nearY, abs_le.mp pitch])
  have shift (c) : |F.position p.2 c - F.position t c| ≤ 1 / 50 := by
    have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul p.2 t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at lip
    exact lip.trans nt
  apply nt.not_gt
  apply slabs.excluded site.live
  refine ⟨by linarith [site.time.1, abs_le.mp nt], by linarith [site.time.2, abs_le.mp nt], ?_⟩
  have room := site.room
  have left : F.position t a + 2 ≤ X i - 1 := by
    linarith [room.1, abs_le.mp nearX, abs_le.mp (shift a)]
  have right : X i + 1 ≤ F.position t b - 2 := by
    linarith [room.2, abs_le.mp nearX, abs_le.mp (shift b)]
  rcases le_total (X i) (X j) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at off
    exact ⟨i, j, 1, abs_one, by linarith, by linarith [off.2], rfl, off,
      by constructor <;> linarith [abs_le.mp pitch]⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at off
  exact ⟨j, i, -1, by simp, by linarith [off.2], by linarith,
    by rw [add_comm], off, by constructor <;> linarith [abs_le.mp pitch]⟩

/-- Location relative to the nominal top of the lower tile, in
the coordinates for the given normal. -/
def Contact.nearFace (K : Contact ι) (tile : ι → UnitSquare) (p : Point) :=
  let q := K.normal.physical.symm p
  |q.1 - (K.low tile).center.1| ≤ 1 ∧ |q.2 - (K.low tile).center.2 - 1 / 2| ≤ 3 / 200

theorem Contact.near_of_gap {K : Contact ι} {tile : ι → UnitSquare} {p z : Point}
    {η c w : ℝ} (D : K.Valid tile η c w) (hz : z ∈ K.gap tile c w)
    (close : dist p z ≤ 1 / 200) : K.nearFace tile p := by
  let x := K.normal.physical.symm z
  have h := D.segment.safe x.1 hz.1
  have edge := abs_le.mp (face_error h.small h.lower
    (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2) (h.xa.trans (by linarith [h.pos])))
  rw [← K.normal.physical.symm.dist_map, Prod.dist_eq, max_le_iff,
    Real.dist_eq, Real.dist_eq] at close
  unfold nearFace
  dsimp only
  have top := abs_le.mp (face_error h.small h.upper
    (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2) (h.xb.trans (by linarith [h.pos])))
  have lo : face (K.low tile) (1 / 2) x.1 < x.2 := hz.2.1
  have hi : x.2 < face (K.high tile) (-(1 / 2)) x.1 := hz.2.2
  constructor
  · exact abs_le.mpr (by constructor <;> linarith [h.pos, abs_le.mp close.1, abs_le.mp h.xa])
  exact abs_le.mpr (by
    constructor <;> linarith [h.small, h.lower, h.upper, abs_le.mp h.pitch, abs_le.mp close.2])

end SquarePacking.WastedSpace.SharpWaste.Charging
