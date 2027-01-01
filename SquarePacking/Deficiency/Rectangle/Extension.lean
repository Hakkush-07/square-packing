module

public import SquarePacking.Deficiency.Rectangle.Padding
public import SquarePacking.Geometry.RealExteriorGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding upright rows above a wide rectangle

Only the original rectangle has to witness strict compression. Filling
the remaining rows gives a square with the same waste and the same tilted
tiles, so estimates on the completed plane can use the square results.
-/

public section

open Set MeasureTheory

namespace SquarePacking.Deficiency.Rectangle

variable {n k m r : ℕ}

/-- The extra tiles are upright and have no interior point on the old board. -/
structure SquareExtension (P : Packing (Fin m) n k) (Q : Packing (Fin r) n n) : Prop where
  waste : Q.waste = P.waste
  original : ∀ i, ∃ j, Q.tile j = P.tile i
  tiles : ∀ j, (∃ i, Q.tile j = P.tile i) ∨
    ((Q.tile j).inclination = 0 ∧ ∀ z ∈ (Q.tile j).openTile, (k : ℝ) < z.2)

theorem square_extension (P : Packing (Fin m) n k) (le : k ≤ n) :
    ∃ r : ℕ, ∃ Q : Packing (Fin r) n n, SquareExtension P Q := by
  let t := n - k
  have eq : (k : ℝ) + t = n := by exact_mod_cast Nat.add_sub_of_le le
  let R := (P.swapAxes.appendRight (integerGrid t n) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).swapAxes.enlarge le_rfl eq.le
  let I := Fin m ⊕ (Fin t × Fin n)
  let e := (Fintype.equivFin I).symm
  refine ⟨_, R.reindex e, ?_, ?_, ?_⟩
  · rw [Packing.reindex_waste]
    simp only [Packing.waste, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_add, Nat.cast_mul]
    linear_combination -(n : ℝ) * eq
  · intro i
    refine ⟨e.symm (.inl i), ?_⟩
    change R.tile (e (e.symm (.inl i))) = P.tile i
    rw [e.apply_symm_apply]
    change (P.tile i).swapAxes.swapAxes = P.tile i
    simp [UnitSquare.swapAxes]
  intro j
  change (∃ i, R.tile (e j) = P.tile i) ∨ _
  simp only [Packing.reindex]
  cases e j with
  | inl i =>
    left
    refine ⟨i, ?_⟩
    change (P.tile i).swapAxes.swapAxes = P.tile i
    simp [UnitSquare.swapAxes]
  | inr i =>
    right
    let q := (integerGrid t n).tile i
    change ((q.translate (k, 0)).swapAxes).inclination = 0 ∧
      ∀ z ∈ (q.translate (k, 0)).swapAxes.openTile, (k : ℝ) < z.2
    constructor
    · simp [q, integerGrid, gridSquare, UnitSquare.inclination, UnitSquare.swapAxes,
        UnitSquare.translate]
    intro z hz
    rw [UnitSquare.openTile_swapAxes] at hz
    have h := (integerGrid t n).openTile_subset i
      ((UnitSquare.mem_openTile_translate _ _ _).mp hz)
    exact sub_pos.mp h.1.1

namespace SquareExtension

variable {P : Packing (Fin m) n k} {Q : Packing (Fin r) n n}

/-- A density that vanishes on upright tiles is unchanged everywhere. -/
theorem density (ext : SquareExtension P Q) (f : UnitSquare → ℝ)
    (zero : ∀ q, q.inclination = 0 → f q = 0) :
    Q.weightDensity (f ∘ Q.tile) = P.weightDensity (f ∘ P.tile) := by
  funext z
  by_cases hit : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := hit
    obtain ⟨j, eq⟩ := ext.original i
    have hj : z ∈ (Q.tile j).openTile := eq.symm ▸ hi
    rw [P.weightDensity_of_mem _ hi, Q.weightDensity_of_mem _ hj]
    simp only [Function.comp_apply, eq]
  rw [P.weightDensity_of_outside _ (not_exists.mp hit)]
  by_cases inside : ∃ j, z ∈ (Q.tile j).openTile
  · obtain ⟨j, hj⟩ := inside
    rw [Q.weightDensity_of_mem _ hj]
    rcases ext.tiles j with ⟨i, eq⟩ | extra
    · exact (hit ⟨i, eq ▸ hj⟩).elim
    exact zero _ extra.1
  exact Q.weightDensity_of_outside _ (not_exists.mp inside)

theorem sum (ext : SquareExtension P Q) (f : UnitSquare → ℝ)
    (zero : ∀ q, q.inclination = 0 → f q = 0) :
    ∑ j, f (Q.tile j) = ∑ i, f (P.tile i) := by
  simpa only [Packing.integral_weightDensity, Function.comp_apply] using
    congrArg (fun g : Point → ℝ => ∫ z, g z) (ext.density f zero)

end SquareExtension

end SquarePacking.Deficiency.Rectangle
