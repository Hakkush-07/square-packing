module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Unit hypercubes and finite packings in Euclidean space

Physical coordinates use the product Lebesgue measure. An orientation acts on the same
coordinates with their Euclidean inner product, so tiles may be rotated independently.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The container with opposite vertices at the origin and the constant vector `x`. -/
def container (d : ℕ) (x : ℝ) : Set (Point d) := Icc 0 (fun _ => x)

theorem volume_container (d : ℕ) (x : ℝ) : volume (container d x) = ENNReal.ofReal x ^ d := by
  simp [container, Real.volume_Icc_pi]

/-- A unit hypercube centered at a point, in an arbitrary orthogonal orientation. -/
structure UnitCube (d : ℕ) where
  center : Point d
  orientation : Euclidean d ≃ₗᵢ[ℝ] Euclidean d

namespace UnitCube

variable {d : ℕ}

/-- The linear map taking physical displacement to displacement in the frame of the cube. -/
def frame (q : UnitCube d) : Point d ≃L[ℝ] Point d :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  (e.symm.trans q.orientation.symm.toContinuousLinearEquiv).trans e

def coord (q : UnitCube d) (p : Point d) : Point d := q.frame (p - q.center)

def closedTile (q : UnitCube d) : Set (Point d) :=
  q.coord ⁻¹' Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

def openTile (q : UnitCube d) : Set (Point d) :=
  q.coord ⁻¹' univ.pi (fun _ => Ioo (-(1 / 2 : ℝ)) (1 / 2))

theorem mem_closedTile {q : UnitCube d} {p : Point d} :
    p ∈ q.closedTile ↔ ∀ j, |q.coord p j| ≤ 1 / 2 := by
  change (_ ∧ _) ↔ _
  simp only [abs_le, forall_and]
  rfl

theorem mem_openTile {q : UnitCube d} {p : Point d} :
    p ∈ q.openTile ↔ ∀ j, |q.coord p j| < 1 / 2 := by
  simp [openTile, abs_lt, Set.mem_pi]

theorem openTile_subset_closedTile (q : UnitCube d) : q.openTile ⊆ q.closedTile :=
  fun _ hp => mem_closedTile.mpr fun j => (mem_openTile.mp hp j).le

theorem continuous_coord (q : UnitCube d) : Continuous q.coord :=
  q.frame.continuous.comp (continuous_id.sub continuous_const)

theorem isClosed_closedTile (q : UnitCube d) : IsClosed q.closedTile :=
  isClosed_Icc.preimage q.continuous_coord

theorem isOpen_openTile (q : UnitCube d) : IsOpen q.openTile :=
  (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage q.continuous_coord

@[simp] theorem interior_closedTile (q : UnitCube d) : interior q.closedTile = q.openTile := by
  let e := (Homeomorph.addRight (-q.center)).trans q.frame.toHomeomorph
  have he : q.coord = e := funext fun p => by simp [coord, e, sub_eq_add_neg]
  rw [closedTile, openTile, he, ← e.preimage_interior, ← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [interior_Icc]

theorem measurePreserving_coord (q : UnitCube d) : MeasurePreserving q.coord volume volume :=
  (PiLp.volume_preserving_ofLp (Fin d)).comp (q.orientation.symm.measurePreserving.comp
    ((PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_sub_right volume q.center)))

@[simp] theorem volume_openTile (q : UnitCube d) : volume q.openTile = 1 := by
  rw [openTile, q.measurePreserving_coord.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  norm_num

@[simp] theorem volume_closedTile (q : UnitCube d) : volume q.closedTile = 1 := by
  rw [closedTile, q.measurePreserving_coord.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  norm_num

end UnitCube

/-- Shared faces are allowed. Each unit cube has its own orthogonal frame. -/
structure Packing (d : ℕ) (ι : Type*) (x : ℝ) where
  tile : ι → UnitCube d
  contained : ∀ i, (tile i).closedTile ⊆ container d x
  disjoint : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile

namespace Packing

variable {d : ℕ} {ι : Type*} {x : ℝ}

def ofEmbedding {κ : Type*} (P : Packing d ι x) (e : κ ↪ ι) : Packing d κ x where
  tile i := P.tile (e i)
  contained i := P.contained (e i)
  disjoint _ _ hij := P.disjoint (e.injective.ne hij)

theorem card_le_volume [Fintype ι] (P : Packing d ι x) (hx : 0 ≤ x) :
    (Fintype.card ι : ℝ) ≤ x ^ d := by
  have h := measure_mono (μ := volume) (iUnion_subset fun i =>
    (P.tile i).openTile_subset_closedTile.trans (P.contained i))
  rw [measure_iUnion P.disjoint (fun i => (P.tile i).isOpen_openTile.measurableSet),
    volume_container, ← ENNReal.ofReal_pow hx] at h
  simpa [tsum_fintype, ENNReal.toReal_ofReal (pow_nonneg hx d)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end Packing

/-- The integer grid, with all cubes in the identity orientation. -/
def integerGrid (d k : ℕ) : Packing d (Fin d → Fin k) k where
  tile u := ⟨fun j => (u j : ℝ) + 1 / 2, LinearIsometryEquiv.refl ℝ (Euclidean d)⟩
  contained u p hp := by
    have h := UnitCube.mem_closedTile.mp hp
    change (∀ j, 0 ≤ p j) ∧ ∀ j, p j ≤ k
    constructor <;> intro j <;>
      have hj : |p j - ((u j : ℝ) + 1 / 2)| ≤ 1 / 2 := h j
    · linarith [(abs_le.mp hj).1, show (0 : ℝ) ≤ (u j).val by positivity]
    · have hk : ((u j).val : ℝ) + 1 ≤ k := by exact_mod_cast (u j).isLt
      linarith [(abs_le.mp hj).2]
  disjoint u v huv := by
    apply Set.disjoint_left.mpr
    intro p hu hv
    apply huv
    funext j
    have ha : |p j - ((u j : ℝ) + 1 / 2)| < 1 / 2 := UnitCube.mem_openTile.mp hu j
    have hb : |p j - ((v j : ℝ) + 1 / 2)| < 1 / 2 := UnitCube.mem_openTile.mp hv j
    apply Fin.ext
    rcases lt_trichotomy (u j).val (v j).val with h | h | h
    · have : ((u j).val : ℝ) + 1 ≤ (v j).val := by exact_mod_cast h
      linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).1]
    · exact h
    · have : ((v j).val : ℝ) + 1 ≤ (u j).val := by exact_mod_cast h
      linarith [(abs_lt.mp hb).2, (abs_lt.mp ha).1]

end SquarePacking.HypercubePacking
