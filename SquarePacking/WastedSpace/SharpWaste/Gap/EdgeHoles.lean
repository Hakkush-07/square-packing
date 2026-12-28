module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CornerPieces
import Mathlib.Tactic.Ring

/-! # Edge phase differences are exactly the Fourier moments of edge holes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b : ℝ}
    {p r : ι} {line : ℝ → Point}

def edgeHoles (q : ι → UnitSquare) (line : ℝ → Point) (a b : ℝ) :=
  Icc a b \ ⋃ i, line ⁻¹' (q i).openTile

/-- Use a single open chord or the empty set per high tile. The cut
formula accounts for both endpoints without sorting any intervals. -/
theorem edge_moment (ab : a ≤ b)
    (dis : Pairwise fun i l => Disjoint (q i).openTile (q l).openTile)
    (clean : ∀ t ∈ Icc a b, ∀ i, line t ∈ (q i).openTile → i ∈ H)
    (u : ι → ℝ) (chord : ∀ i ∈ H,
      line ⁻¹' (q i).openTile = Ioo (u i) (u i + 1) ∨ line ⁻¹' (q i).openTile = ∅)
    (left : line a ∈ (q p).openTile) (right : line b ∈ (q r).openTile) :
    chordMoment (edgeHoles q line a b) = gridPhase (u r) - gridPhase (u p) := by
  classical
  let I := fun i => line ⁻¹' (q i).openTile
  let J := fun i => Icc a b ∩ I i
  have mj (i) (hi : i ∈ H) : MeasurableSet (J i) := by
    apply measurableSet_Icc.inter
    rcases chord i hi with eq|eq <;> simp [I,eq]
  have dj : ∀ i ∈ H, ∀ l ∈ H, i ≠ l → Disjoint (J i) (J l) := by
    intro i _ l _ ne
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (dis ne) ha.2 hb.2
  have eq : edgeHoles q line a b = (Icc a b \ ⋃ i ∈ H, J i) := by
    ext z
    refine and_congr_right fun hz => not_congr ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨i,clean z hz i hi,hz,hi⟩
    obtain ⟨i,_,_,hi⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨i,hi⟩
  let term := fun i t => (I i).indicator (fun z => gridPhase z - gridPhase (u i)) t
  have cost (i) (hi : i ∈ H) : chordMoment (J i) = term i b - term i a := by
    rcases chord i hi with c|c
    · simpa only [J,I,term,c,chordEnd] using cut_chord (u i) ab
    simp [J,I,term,c,chordMoment]
  have atEnd (t) (ht : t ∈ Icc a b) (i) (hit : line t ∈ (q i).openTile) :
      ∑ l ∈ H, term l t = gridPhase t - gridPhase (u i) := by
    rw [Finset.sum_eq_single_of_mem i (clean t ht i hit)]
    · exact indicator_of_mem (show t ∈ I i from hit) _
    intro l _ ne
    exact indicator_of_notMem (show t ∉ I l from disjoint_left.mp (dis ne.symm) hit) _
  have ig : IntegrableOn (mode 1) (Icc a b) :=
    (continuous_mode 1).continuousOn.integrableOn_compact isCompact_Icc
  have sub (i) (_ : i ∈ H) : J i ⊆ Icc a b := inter_subset_left
  have split : chordMoment (edgeHoles q line a b) =
      chordMoment (Icc a b) - ∑ i ∈ H, chordMoment (J i) := by
    rw [eq,chordMoment,setIntegral_sdiff (H.measurableSet_biUnion mj) ig (iUnion₂_subset sub),
      integral_biUnion_finset H mj dj (fun i hi => ig.mono_set (sub i hi)),mul_sub,Finset.mul_sum]
    rfl
  rw [split,chord_interval ab,Finset.sum_congr rfl cost,Finset.sum_sub_distrib,
    atEnd b (right_mem_Icc.mpr ab) r right,atEnd a (left_mem_Icc.mpr ab) p left]
  ring

theorem hole_length {U : Set ℝ} (sub : U ⊆ Icc a b) :
    ‖chordMoment U‖ ≤ 2 * Real.pi * (volume U).toReal := by
  have fin : volume U < ∞ := (measure_mono sub).trans_lt measure_Icc_lt_top
  rw [chordMoment,norm_mul,frequency,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [measureReal_def] using norm_setIntegral_le_of_norm_le_const
    (f := mode 1) (C := 1) fin (fun z _ => (norm_mode 1 z).le)

end SquarePacking.WastedSpace.SharpWaste.Gap
