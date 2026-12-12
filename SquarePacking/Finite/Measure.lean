module

public import SquarePacking.Deficiency.Basic

/-! # Density certificates for a board of prescribed size

A density may extend outside the board. Count its entire mass, but require
unit mass only on tiles inside the board. Absolute continuity lets us count
even when the closed tiles touch.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite

/-- A finite mass assignment that gives zero mass to tile boundaries. -/
structure Density where
  μ : Measure Point
  finite : μ univ ≠ ⊤
  ac : μ ≪ volume

namespace Density

def mass (D : Density) (q : UnitSquare) : ℝ := D.μ.real q.closedTile

def total (D : Density) : ℝ := D.μ.real univ

def Covers (D : Density) (a b : ℝ) : Prop :=
  ∀ q : UnitSquare, q.closedTile ⊆ rect a b → 1 ≤ D.mass q

theorem mass_eq_open (D : Density) (q : UnitSquare) : D.mass q = D.μ.real q.openTile := by
  have hz : volume (q.closedTile \ q.openTile) = 0 := by
    rw [measure_sdiff q.openTile_subset_closedTile q.isOpen_openTile.measurableSet.nullMeasurableSet
      (by simp)]
    simp
  apply measureReal_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (D.ac hz)] with x hx
  exact ⟨fun h => by_contra fun hn => hx ⟨h, hn⟩, fun h => q.openTile_subset_closedTile h⟩

theorem sum_le_total_of_disjoint (D : Density) {ι : Type*} [Fintype ι]
    (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) :
    ∑ i, D.mass (tile i) ≤ D.total := by
  have finite (S : Set Point) : D.μ S ≠ ⊤ :=
    ((measure_mono (subset_univ S)).trans_lt (lt_top_iff_ne_top.mpr D.finite)).ne
  simp_rw [mass_eq_open]
  rw [← measureReal_iUnion_fintype hd
    (fun i => (tile i).isOpen_openTile.measurableSet) (fun _ => finite _)]
  exact measureReal_mono (subset_univ _) D.finite

theorem sum_le_total (D : Density) {ι : Type*} [Fintype ι] {a b : ℝ} (P : Packing ι a b) :
    ∑ i, D.mass (P.tile i) ≤ D.total :=
  D.sum_le_total_of_disjoint P.tile P.disjoint

theorem capacity_le_total {D : Density} {a b : ℝ} (h : D.Covers a b) :
    (packingNumber a b : ℝ) ≤ D.total := by
  obtain ⟨P⟩ := packingNumber_attained a b
  calc
    _ = ∑ _ : Fin (packingNumber a b), (1 : ℝ) := by simp
    _ ≤ ∑ i, D.mass (P.tile i) := Finset.sum_le_sum fun i _ => h _ (P.contained i)
    _ ≤ D.total := D.sum_le_total P

end Density

/-- A single-tile covering certificate with total mass strictly below the excluded count. -/
def BoardCertificate (n : ℕ) (L : ℝ) : Prop :=
  ∃ D : Density, D.total < n ∧ D.Covers L L

theorem BoardCertificate.capacity {n : ℕ} {L : ℝ} (h : BoardCertificate n L) :
    packingNumber L L < n := by
  obtain ⟨D, ht, hc⟩ := h
  exact_mod_cast (Density.capacity_le_total hc).trans_lt ht

/-- Attainment converts an exclusion at the endpoint into a strict side bound. -/
theorem BoardCertificate.strict {n : ℕ} {L : ℝ} (h : BoardCertificate n L) :
    L < minimumSide n := by
  by_contra! hle
  obtain ⟨hL, hp⟩ := minimumSide_le_iff.mp hle
  exact h.capacity.not_ge ((nonempty_packing_iff hL hL).mp hp)

/-- The six isolated boards before the periodic construction applies. -/
structure SmallBoards : Prop where
  n37 : BoardCertificate 37 (6 + 1 / 2)
  n51 : BoardCertificate 51 (7 + 1 / 2)
  n67 : BoardCertificate 67 (8 + 1 / 2)
  n85 : BoardCertificate 85 (9 + 1 / 2)
  n105 : BoardCertificate 105 (10 + 1 / 2)
  n127 : BoardCertificate 127 (11 + 1 / 2)

end SquarePacking.Finite
