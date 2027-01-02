module

public import SquarePacking.Finite.EightDeletions.Selectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eight deletions from square grids

Each table entry weights the fraction of a cell or segment inside a closed tile.
Strict enlargement separates even the tile boundaries and permits small rotations.
The external subdivision therefore needs only a single tilted tile at a time.
-/

@[expose] public section

open MeasureTheory Set

namespace SquarePacking.Finite
namespace EightDeletions

abbrev Cell (k d : ℕ) := Fin (d * k / 2) × Fin (d * k / 2)
abbrev Segment (k d : ℕ) := Fin (k / 2) × Fin (d * k / 2)

/-- Quarter-board densities in units of 2⁻³² for a board of side k with d cells
per unit length. Line index zero refers to x = 1. -/
structure Table (k d : ℕ) where
  area : Cell k d → ℕ
  line : Segment k d → ℕ

variable {k d : ℕ}

/-- Unit mass in the integer scale of the table. A cell has area 1/d²
and a line segment has length 1/d. -/
def unitMass (d : ℕ) : ℕ := d ^ 2 * 2 ^ 32

/-- A central line is its own reflection. Only its first copy carries weight. -/
def Table.reflected (w : Table k d) (i : Segment k d) : ℕ :=
  if 2 * (i.1.val + 1) = k then 0 else w.line i

def Table.mass (w : Table k d) : ℕ :=
  4 * (∑ i, w.area i) + 4 * d * ((∑ i, w.line i) + ∑ i, w.reflected i)

noncomputable section

def reflect (k : ℕ) (b : Bool) (x : ℝ) := if b then k - x else x

/-- Four copies of a cell, parametrized by the unit square. -/
def cell (i : Cell k d) (b : Bool × Bool) (p : Point) : Point :=
  (reflect k b.1 ((i.1.val + p.1) / d), reflect k b.2 ((i.2.val + p.2) / d))

/-- On either side of the board, reflect along the line and transpose. -/
def segment (far : Bool) (i : Segment k d) (b : Bool × Bool) (t : ℝ) : Point :=
  let x := reflect k far (i.1.val + 1)
  let y := reflect k b.2 ((i.2.val + t) / d)
  if b.1 then (y, x) else (x, y)

variable {α ι ρ : Type} [MeasureSpace α] [Fintype ι] [Fintype ρ]

/-- Sum the weighted fractions lying in the tile over all copies. -/
def charge (U : Set α) (f : ι → ρ → α → Point) (w : ι → ℕ) (q : UnitSquare) : ℝ :=
  ∑ i, (w i : ℝ) * ∑ b, volume.real (U ∩ f i b ⁻¹' q.closedTile)

def Table.score (w : Table k d) (q : UnitSquare) : ℝ :=
  charge (rect 1 1) cell w.area q +
    (d : ℝ) * (charge (Icc 0 1) (segment false) w.line q +
      charge (Icc 0 1) (segment true) w.reflected q)

/-- The geometric input to each proof, expressed in table units. -/
def Table.Covers (w : Table k d) : Prop :=
  ∀ q : UnitSquare, q.closedTile ⊆ rect k k → SevenDeletions.Tilted q →
    (unitMass d : ℝ) ≤ w.score q

variable {n : ℕ} {tile : Fin n → UnitSquare}

private theorem charge_sum_le {U : Set α} (hu : MeasurableSet U) (hvol : volume U = 1)
    (f : ι → ρ → α → Point) (hf : ∀ i b, Measurable (f i b)) (w : ι → ℕ)
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ j, charge U f w (tile j) ≤ Fintype.card ρ * ((∑ i, w i : ℕ) : ℝ) := by
  have one (i : ι) (b : ρ) :
      ∑ j, volume.real (U ∩ f i b ⁻¹' (tile j).closedTile) ≤ 1 := by
    have fin : volume U ≠ ⊤ := by simp [hvol]
    have pair : Pairwise fun j k =>
        Disjoint (U ∩ f i b ⁻¹' (tile j).closedTile) (U ∩ f i b ⁻¹' (tile k).closedTile) :=
      fun _ _ h => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hd h) hx.2 hy.2
    rw [← measureReal_iUnion_fintype pair
      (fun j => hu.inter ((tile j).isClosed_closedTile.measurableSet.preimage (hf i b)))
      (fun _ => measure_ne_top_of_subset inter_subset_left fin)]
    exact (measureReal_mono (iUnion_subset fun _ => inter_subset_left) fin).trans_eq
      (by simp [measureReal_def, hvol])
  unfold charge
  rw [Finset.sum_comm, Nat.cast_sum, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun b _ => one i b).trans_eq (by simp)) (Nat.cast_nonneg _)

/-- Every reflected cell and every charged line segment spends at most its
whole weight on a family of pairwise disjoint closed tiles. -/
theorem Table.sum_le (w : Table k d)
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ j, w.score (tile j) ≤ w.mass := by
  have area := charge_sum_le (U := rect 1 1) (by unfold rect; measurability)
    (by simp [Packing.volume_rect]) cell
    (fun i b => by
      rcases b with ⟨_ | _, _ | _⟩ <;> unfold cell <;> dsimp [reflect] <;> fun_prop)
    w.area hd
  have line (far : Bool) (a : Segment k d → ℕ) := charge_sum_le (U := Icc (0 : ℝ) 1)
    measurableSet_Icc (by simp [Real.volume_Icc]) (segment (k := k) (d := d) far)
    (fun i b => by
      cases far <;> rcases b with ⟨_ | _, _ | _⟩ <;>
        unfold segment <;> dsimp [reflect] <;> fun_prop)
    a hd
  have near := line false w.line
  have other := line true w.reflected
  simp only [score, Finset.sum_add_distrib, mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at area near other
  have lines := mul_le_mul_of_nonneg_left (add_le_add near other) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  linarith only [area, lines]

end

/-- A one-tile cover of mass below n rules out every smaller container.
The grid supplies the matching upper bound. -/
theorem Table.exact_side {w : Table k d} (cover : w.Covers)
    (cost : w.mass < n * unitMass d) (hn : n ≤ k ^ 2) : minimumSide n = k := by
  refine le_antisymm ((minimumSide_mono hn).trans_eq (minimumSide_sq k)) ?_
  by_contra! h
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained n
  obtain ⟨tile, inside, tilt, hd⟩ := SevenDeletions.exists_tilted P hx h
  have bad : (n : ℝ) * unitMass d ≤ w.mass := calc
    _ = ∑ _ : Fin n, (unitMass d : ℝ) := by simp
    _ ≤ ∑ i, w.score (tile i) := Finset.sum_le_sum fun i _ => cover _ (inside i) (tilt i)
    _ ≤ _ := w.sum_le hd
  exact cost.not_ge (by exact_mod_cast bad)

end EightDeletions

open EightDeletions

theorem minimumSide_353 {w : Table 19 48} (mass : w.mass = 3493142014025008)
    (cover : w.Covers) : minimumSide 353 = 19 := by
  simpa using Table.exact_side (n := 353) cover (by rw [mass]; decide) (by decide)

theorem minimumSide_353_interval {w : Table 19 48} (mass : w.mass = 3493142014025008)
    (cover : w.Covers) {n : ℕ} (lo : 353 ≤ n) (hi : n ≤ 361) : minimumSide n = 19 := by
  refine le_antisymm ?_ ((minimumSide_353 mass cover).symm.trans_le (minimumSide_mono lo))
  simpa using (minimumSide_mono (show n ≤ 19 ^ 2 by omega)).trans_eq (minimumSide_sq 19)

theorem minimumSide_392 {w : Table 20 24} (mass : w.mass = 969767858077376)
    (cover : w.Covers) : minimumSide 392 = 20 := by
  simpa using Table.exact_side (n := 392) cover (by rw [mass]; decide) (by decide)

theorem minimumSide_392_interval {w : Table 20 24} (mass : w.mass = 969767858077376)
    (cover : w.Covers) {n : ℕ} (lo : 392 ≤ n) (hi : n ≤ 400) : minimumSide n = 20 := by
  refine le_antisymm ?_ ((minimumSide_392 mass cover).symm.trans_le (minimumSide_mono lo))
  simpa using (minimumSide_mono (show n ≤ 20 ^ 2 by omega)).trans_eq (minimumSide_sq 20)

theorem minimumSide_433 {w : Table 21 24} (mass : w.mass = 1071195987314708)
    (cover : w.Covers) : minimumSide 433 = 21 := by
  simpa using Table.exact_side (n := 433) cover (by rw [mass]; decide) (by decide)

theorem minimumSide_433_interval {w : Table 21 24} (mass : w.mass = 1071195987314708)
    (cover : w.Covers) {n : ℕ} (lo : 433 ≤ n) (hi : n ≤ 441) : minimumSide n = 21 := by
  refine le_antisymm ?_ ((minimumSide_433 mass cover).symm.trans_le (minimumSide_mono lo))
  simpa using (minimumSide_mono (show n ≤ 21 ^ 2 by omega)).trans_eq (minimumSide_sq 21)

/-- The five local certificates. The two selector witnesses and three tables
use different normalizations for mass. -/
structure EightDeletions.ExactChecks : Prop where
  side17 : ∃ w : Witness 17, w.mass = 280378745800 ∧ w.Covers
  side18 : ∃ w : Witness 18, w.mass = 315326047760 ∧ w.Covers
  side19 : ∃ w : Table 19 48, w.mass = 3493142014025008 ∧ w.Covers
  side20 : ∃ w : Table 20 24, w.mass = 969767858077376 ∧ w.Covers
  side21 : ∃ w : Table 21 24, w.mass = 1071195987314708 ∧ w.Covers

/-- The remaining planar equalities, supplied by the cited results. -/
structure EightDeletions.Cited : Prop where
  side13 : minimumSide 161 = 13
  side14 : minimumSide 188 = 14
  side15 : minimumSide 217 = 15
  side16 : minimumSide 248 = 16
  side22 : minimumSide 476 = 22
  side23 : minimumSide 521 = 23
  large : ∀ k : ℕ, 24 ≤ k → minimumSide (k ^ 2 - 8) = k

variable (checks : EightDeletions.ExactChecks) (cited : EightDeletions.Cited)
include checks cited

theorem minimumSide_eight_deletions {k : ℕ} (hk : 13 ≤ k) :
    minimumSide (k ^ 2 - 8) = k := by
  by_cases h : 24 ≤ k
  · exact cited.large k h
  interval_cases k
  · simpa using cited.side13
  · simpa using cited.side14
  · simpa using cited.side15
  · simpa using cited.side16
  · obtain ⟨_, mass, cover⟩ := checks.side17
    simpa using minimumSide_281 mass cover
  · obtain ⟨_, mass, cover⟩ := checks.side18
    simpa using minimumSide_316 mass cover
  · obtain ⟨_, mass, cover⟩ := checks.side19
    simpa using minimumSide_353 mass cover
  · obtain ⟨_, mass, cover⟩ := checks.side20
    simpa using minimumSide_392 mass cover
  · obtain ⟨_, mass, cover⟩ := checks.side21
    simpa using minimumSide_433 mass cover
  · simpa using cited.side22
  · simpa using cited.side23

theorem minimumSide_eight_deletions_interval {k n : ℕ} (hk : 13 ≤ k)
    (lo : k ^ 2 - 8 ≤ n) (hi : n ≤ k ^ 2) : minimumSide n = k :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_sq k))
    ((minimumSide_eight_deletions checks cited hk).symm.trans_le (minimumSide_mono lo))

end SquarePacking.Finite
