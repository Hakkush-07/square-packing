module

public import SquarePacking.Finite.SevenDeletions.Projection
public import SquarePacking.Finite.SevenDeletions.Tilt

/-! # Counting a family of directional selectors

A curve describes one row of a certificate, including the constant curve
for a point mass. Its projection in each direction is continuous in the
row parameter. No restriction on the number of angular sectors is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.Directional

open SevenDeletions.Projection

abbrev Curve := ℝ → Point → ℝ

def claim (f : Curve) (q : UnitSquare) : Set ℝ :=
  Icc 0 1 ∩ {t | ∀ v, f t v ∈ Icc (lower q v) (upper q v)}

variable {f : Curve} {n : ℕ}

theorem measurable (hf : ∀ v, Continuous fun t => f t v) (q : UnitSquare) :
    MeasurableSet (claim f q) := by
  apply MeasurableSet.inter measurableSet_Icc
  simp only [ofPred_forall]
  exact (isClosed_iInter fun v => isClosed_Icc.preimage (hf v)).measurableSet

theorem matches_iff {g : Point → ℝ} {q : UnitSquare} :
    Selector.matchesProjections g q ↔ ∀ v, g v ∈ Icc (lower q v) (upper q v) := by
  constructor
  · intro h v
    obtain ⟨⟨p, hp, hl⟩, r, hr, hu⟩ := h v
    exact ⟨(mem hp v).1.trans hl, hu.trans (mem hr v).2⟩
  · intro h v
    obtain ⟨p, hp, hl⟩ := (endpoints q v).1.1
    obtain ⟨r, hr, hu⟩ := (endpoints q v).2.1
    exact ⟨⟨p, hp, hl.le.trans (h v).1⟩, r, hr, (h v).2.trans hu.ge⟩

/-- A point in the inscribed disk belongs to the tile at every angle. -/
theorem mem_of_disk {q : UnitSquare} {p : Point}
    (disk : (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 ≤ 1 / 4) : p ∈ q.closedTile := by
  have rot : (q.coord p).1 ^ 2 + (q.coord p).2 ^ 2 =
      (p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2 := by
    unfold UnitSquare.coord
    linear_combination ((p.1 - q.center.1) ^ 2 + (p.2 - q.center.2) ^ 2) *
      Real.sin_sq_add_cos_sq q.angle
  have half (a : ℝ) (ha : a ^ 2 ≤ 1 / 4) : a ∈ Icc (-(1 / 2)) (1 / 2) := by
    constructor <;> nlinarith
  exact ⟨half _ (by linarith [sq_nonneg (q.coord p).2]),
    half _ (by linarith [sq_nonneg (q.coord p).1])⟩

/-- Strict separation makes the parameter sets pairwise disjoint. -/
theorem sum_le_one (hf : ∀ v, Continuous fun t => f t v) {tile : Fin n → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    ∑ j, volume.real (claim f (tile j)) ≤ 1 := by
  have fin : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have pair : Pairwise fun j l => Disjoint (claim f (tile j)) (claim f (tile l)) :=
    fun _ _ h => disjoint_left.mpr fun _ hj hl =>
      Selector.intersects_of_projections (matches_iff.mpr hj.2) (matches_iff.mpr hl.2) (hd h)
  rw [← measureReal_iUnion_fintype pair (fun _ => measurable hf _)
    (fun _ => measure_ne_top_of_subset inter_subset_left fin)]
  exact (measureReal_mono (iUnion_subset fun _ => inter_subset_left) fin).trans_eq
    (by simp [Real.volume_real_Icc])

/-- The geometric replay only needs to cover tilted tiles. -/
theorem exact_side {k target mass : ℕ} {score : UnitSquare → ℝ}
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect k k → SevenDeletions.Tilted q →
      (target : ℝ) ≤ score q)
    (bound : ∀ tile : Fin n → UnitSquare,
      (Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) →
        ∑ j, score (tile j) ≤ (mass : ℝ))
    (cost : mass < n * target) (hn : n ≤ k ^ 2) : minimumSide n = k := by
  refine le_antisymm ((minimumSide_mono hn).trans_eq (minimumSide_sq k)) ?_
  by_contra! h
  obtain ⟨hx, ⟨P⟩⟩ := minimumSide_attained n
  obtain ⟨tile, inside, tilt, hd⟩ := SevenDeletions.exists_tilted P hx h
  have bad : (n : ℝ) * target ≤ mass := calc
    _ = ∑ _ : Fin n, (target : ℝ) := by simp
    _ ≤ ∑ i, score (tile i) := Finset.sum_le_sum fun i _ => cover _ (inside i) (tilt i)
    _ ≤ _ := bound tile hd
  exact cost.not_ge (by exact_mod_cast bad)

end SquarePacking.Finite.Directional
