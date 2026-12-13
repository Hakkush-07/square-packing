module

public import SquarePacking.CubePacking.SquareSections.Slices
public import SquarePacking.CubePacking.SquareSections.Weights

/-! # From the one-cube certificate to a common plane in the original packing -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking.SquareSections

/-- Contribution of one sampled plane, in integer weight units of 1/100000. -/
def score (q : UnitCube) (j : Plane) (z : ℝ) : ℝ :=
  area j * volume.real (q.sectionAt z) + bonus j * q.squareIndicator z

/-- The geometric inequality certified externally for every unit cube in the slab. -/
def OneCubeBound : Prop :=
  ∀ q : UnitCube, (∀ p ∈ q.closedTile, p 2 ∈ Icc 0 5) →
    100000 ≤ ∑ j, score q j (height j)

private theorem score_at_offset (localBound : OneCubeBound) (q : UnitCube) (u : ℝ)
    (h : ∀ p ∈ q.closedTile, p 2 ∈ Icc u (u + 5)) :
    100000 ≤ ∑ j, score q j (u + height j) := by
  let v : Point3 := ![0, 0, u]
  let Q : UnitCube := ⟨q.center - v, q.orientation⟩
  have tile (p : Point3) : p ∈ Q.closedTile ↔ p + v ∈ q.closedTile := by
    let box : Set Point3 := Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)
    change q.frame (p - (q.center - v)) ∈ box ↔ q.frame (p + v - q.center) ∈ box
    rw [show p - (q.center - v) = p + v - q.center by abel]
  have sec (z : ℝ) : Q.sectionAt z = q.sectionAt (u + z) := by
    ext p
    change atHeight z p ∈ Q.closedTile ↔ _
    rw [tile]
    change _ ↔ atHeight (u + z) p ∈ q.closedTile
    have eq : atHeight z p + v = atHeight (u + z) p := by
      ext j
      fin_cases j <;> simp [atHeight, v, add_comm]
    rw [eq]
  have lower := localBound Q (fun p hp => by
    have ht := h (p + v) ((tile p).mp hp)
    change u ≤ p 2 + u ∧ p 2 + u ≤ u + 5 at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  convert lower using 1
  apply Finset.sum_congr rfl
  intro j _
  have square : Q.containsSquareAt (height j) ↔ q.containsSquareAt (u + height j) := by
    unfold UnitCube.containsSquareAt
    rw [sec]
  by_cases hj : Q.containsSquareAt (height j)
  · simp only [score, UnitCube.squareIndicator, sec, ite_eq_left hj, ite_eq_left (square.mp hj)]
  · simp only [score, UnitCube.squareIndicator, sec, ite_eq_right hj,
      ite_eq_right (square.not.mp hj)]

set_option maxRecDepth 8000 in
/-- The maximizing positive-weight plane carries an actual planar packing at side
`L`. All area and square estimates use one common vertical offset `u`. -/
theorem counting_plane (localBound : OneCubeBound) {ι : Type*} [Fintype ι] {L : ℝ}
    (P : Packing ι L) (hL : 0 ≤ L) (hlt : L < 5) :
    ∃ u ∈ Ioo (L - 5) 0, ∃ k : Plane, 0 < bonus k ∧ Regular P (u + height k) ∧
      (∀ j, 0 < bonus j → (P.squareTiles (u + height j)).card ≤
        (P.squareTiles (u + height k)).card) ∧
      100000 * (Fintype.card ι : ℝ) ≤
        410624 * L ^ 2 + 59600 * (P.squareTiles (u + height k)).card := by
  classical
  obtain ⟨u, hu, reg⟩ := exists_regular_offset P hlt height
  let z := fun j => u + height j
  let count := fun j => (P.squareTiles (z j)).card
  obtain ⟨k, hk, hmax⟩ := bonusPlanes.exists_max_image count bonusPlanes_nonempty
  have max' (j : Plane) (hj : 0 < bonus j) : count j ≤ count k :=
    hmax j ((mem_bonusPlanes j).mpr hj)
  refine ⟨u, hu, k, ((mem_bonusPlanes k).mp hk), reg k, max', ?_⟩
  have pay (i : ι) := score_at_offset localBound (P.tile i) u (fun p hp =>
    ⟨hu.2.le.trans ((P.contained i hp).1 2), ((P.contained i hp).2 2).trans (by linarith [hu.1])⟩)
  have onPlane (j : Plane) : ∑ i, score (P.tile i) j (z j) ≤
      (area j : ℝ) * L ^ 2 + (bonus j : ℝ) * count k := by
    simp only [score, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_squareIndicator]
    apply add_le_add (mul_le_mul_of_nonneg_left ((reg j).sum_area_le hL) (Nat.cast_nonneg _))
    by_cases hj : 0 < bonus j
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (max' j hj)) (Nat.cast_nonneg _)
    · simp [Nat.eq_zero_of_not_pos hj]
  have aw : ∑ j, (area j : ℝ) = 410624 := by exact_mod_cast area_total
  have bw : ∑ j, (bonus j : ℝ) = 59600 := by exact_mod_cast bonus_total
  calc
    100000 * (Fintype.card ι : ℝ) = ∑ _i : ι, (100000 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ i, ∑ j, score (P.tile i) j (z j) := Finset.sum_le_sum fun i _ => pay i
    _ = ∑ j, ∑ i, score (P.tile i) j (z j) := Finset.sum_comm
    _ ≤ ∑ j, ((area j : ℝ) * L ^ 2 + (bonus j : ℝ) * count k) :=
      Finset.sum_le_sum fun j _ => onPlane j
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, aw, bw]

end SquarePacking.CubePacking.SquareSections
