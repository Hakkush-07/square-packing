module

public import SquarePacking.CubePacking.Basic
public import SquarePacking.Deficiency.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases

/-! # Horizontal sections and the central volume-and-surface score -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking

def atHeight (z : ℝ) (p : SquarePacking.Point) : Point3 := ![p.1, p.2, z]

theorem continuous_atHeight (z : ℝ) : Continuous (atHeight z) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_const

/-- Section of a closed unit cube, in the planar coordinates used by `SquarePacking.Packing`. -/
def UnitCube.sectionAt (q : UnitCube) (z : ℝ) : Set SquarePacking.Point :=
  atHeight z ⁻¹' q.closedTile

theorem UnitCube.measurableSet_sectionAt (q : UnitCube) (z : ℝ) : MeasurableSet (q.sectionAt z) :=
  (q.isClosed_closedTile.preimage (continuous_atHeight z)).measurableSet

def UnitCube.containsSquareAt (q : UnitCube) (z : ℝ) : Prop :=
  ∃ t : UnitSquare, t.closedTile ⊆ q.sectionAt z

def centralSlab (k : ℕ) : Set Point3 := {p | p 2 ∈ Icc 1 ((k : ℝ) - 1)}

/-- Volume in the central slab plus half the section area at each face of the slab. -/
def UnitCube.centralScore (q : UnitCube) (k : ℕ) : ℝ :=
  volume.real (q.closedTile ∩ centralSlab k) +
    (volume.real (q.sectionAt 1) + volume.real (q.sectionAt (k - 1 : ℝ))) / 2

theorem sum_volumeReal_le {α ι : Type*} [MeasureSpace α] [Fintype ι]
    {S : ι → Set α} {T : Set α} (hT : volume T ≠ ∞)
    (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hs : ∀ i, S i ⊆ T) : ∑ i, volume.real (S i) ≤ volume.real T := by
  rw [← measureReal_iUnion_fintype hd hm (fun i => (measure_mono (hs i)).trans_lt hT.lt_top |>.ne)]
  exact measureReal_mono (iUnion_subset hs) hT

namespace Packing

variable {ι : Type*} {x : ℝ}

theorem sectionAt_subset (P : Packing ι x) (i : ι) (z : ℝ) :
    (P.tile i).sectionAt z ⊆ rect x x := by
  intro p hp
  have h := P.contained i hp
  exact ⟨⟨h.1 0, h.2 0⟩, ⟨h.1 1, h.2 1⟩⟩

theorem sum_sectionArea_le [Fintype ι] (P : Packing ι x) (hx : 0 ≤ x)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile)
    (z : ℝ) : ∑ i, volume.real ((P.tile i).sectionAt z) ≤ x ^ 2 := by
  have hT := SquarePacking.Packing.volume_rect (b := x) hx
  have h := sum_volumeReal_le (T := rect x x) (by rw [hT]; exact ENNReal.ofReal_ne_top)
    (fun i => (P.tile i).measurableSet_sectionAt z)
    (fun i j hij => (hd hij).preimage (atHeight z)) (fun i => P.sectionAt_subset i z)
  simpa [measureReal_def, hT, ENNReal.toReal_ofReal (mul_nonneg hx hx), pow_two] using h

/-- Choose one inscribed square in each tile on a fixed plane. -/
def inscribedSquares (P : Packing ι x)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile)
    (z : ℝ) (h : ∀ i, (P.tile i).containsSquareAt z) : SquarePacking.Packing ι x x := by
  classical
  choose tile ht using h
  exact ⟨tile, fun i => (ht i).trans (P.sectionAt_subset i z), fun i j hij =>
    ((hd hij).preimage (atHeight z)).mono
      ((tile i).openTile_subset_closedTile.trans (ht i))
      ((tile j).openTile_subset_closedTile.trans (ht j))⟩

theorem card_le_planar_strictPackingNumber [Fintype ι] {k : ℕ} (P : Packing ι x)
    (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile)
    (z : ℝ) (h : ∀ i, (P.tile i).containsSquareAt z) :
    Fintype.card ι ≤ SquarePacking.strictPackingNumber k :=
  (P.inscribedSquares hd z h).card_le_strictPackingNumber hx hxk

theorem sum_centralScore_lt [Fintype ι] {k : ℕ} (hk : 2 ≤ k)
    (P : Packing ι x) (hx : 0 ≤ x) (hxk : x < k)
    (hd : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    ∑ i, (P.tile i).centralScore k < (k : ℝ) ^ 2 * (k - 1) := by
  let lo : Point3 := ![0, 0, 1]
  let hi : Point3 := ![x, x, (k : ℝ) - 1]
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hbox : lo ≤ hi := by
    intro j
    fin_cases j
    · exact hx
    · exact hx
    · change 1 ≤ (k : ℝ) - 1
      linarith
  have hslab : MeasurableSet (centralSlab k) :=
    measurableSet_Icc.preimage (measurable_pi_apply 2)
  have hV := sum_volumeReal_le (T := Icc lo hi) isCompact_Icc.measure_ne_top
    (fun i => (P.tile i).isClosed_closedTile.measurableSet.inter hslab)
    (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
    (fun i p hp => show p ∈ Icc lo hi by
      obtain ⟨hc, hz⟩ := hp
      have hh := P.contained i hc
      exact ⟨fun j => by
        fin_cases j
        · exact hh.1 0
        · exact hh.1 1
        · exact hz.1,
        fun j => by
        fin_cases j
        · exact hh.2 0
        · exact hh.2 1
        · exact hz.2⟩)
  rw [measureReal_def, Real.volume_Icc_pi_toReal hbox, Fin.prod_univ_three] at hV
  change _ ≤ (x - 0) * (x - 0) * (((k : ℝ) - 1) - 1) at hV
  have h₁ := P.sum_sectionArea_le hx hd 1
  have h₂ := P.sum_sectionArea_le hx hd (k - 1 : ℝ)
  simp only [UnitCube.centralScore, Finset.sum_add_distrib, ← Finset.sum_div]
  have hsq := pow_lt_pow_left₀ hxk hx (by decide : 2 ≠ 0)
  have hlt : x ^ 2 * (k - 1 : ℝ) < (k : ℝ) ^ 2 * (k - 1) :=
    mul_lt_mul_of_pos_right hsq (by linarith)
  apply lt_of_le_of_lt _ hlt
  linarith

end Packing

end SquarePacking.CubePacking
