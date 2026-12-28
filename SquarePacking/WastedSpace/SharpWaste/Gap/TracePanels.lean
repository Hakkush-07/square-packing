module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceCells
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnBoxes
public import SquarePacking.WastedSpace.SharpWaste.Gap.GridTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One physical rectangle for a column of trace windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace TraceGrid

/-- The mask has radius 40d. Leave another 8d on each side for
rotation, straight sections and the transverse flow. -/
def center (d : ℝ) (j : ℕ) := left d j + 40 * d

/-- With a slope bound of 4|γ| this covers vertical travel across
the horizontal radius of the full box. -/
def rise (d γ : ℝ) := 196 * |γ| * d

/-- Use s = d or -d to place the middle section on the side from
which the observation was approached. -/
def levels (d s y : ℝ) := Icc (y + 4 * s - d) (y + 4 * s + d)
def bottom (d s γ y : ℝ) := y + 3 * s - (3 * d + rise d γ)
def top (d s γ y : ℝ) := y + 3 * s + (3 * d + rise d γ)

def patch (d s γ : ℝ) (j : ℕ) (y : ℝ) :=
  panelPatch (center d j,y + 4 * s) (48 * d) d (d / 4) γ

def tube (d s γ : ℝ) (j : ℕ) (y : ℝ) :=
  returnBox (center d j - 48 * d) (center d j + 48 * d)
    (bottom d s γ y) (top d s γ y) d

variable {L d s γ y r : ℝ} {j : ℕ}

theorem rise_bounds (nd : 0 ≤ d) (small : 196 * |γ| ≤ 1) :
    rise d γ ∈ Icc 0 d :=
  ⟨by unfold rise; positivity,mul_le_of_le_one_left nd small⟩

theorem tube_eq (d s γ y : ℝ) (j : ℕ) :
    tube d s γ j y = panel (center d j,y + 3 * s) (49 * d) (3 * d + rise d γ) := by
  simp only [tube,returnBox,panel,bottom,top]
  ring_nf

theorem target (d s γ y : ℝ) (j : ℕ) :
    (patch d s γ j y).target =
      Icc (center d j - 48 * d) (center d j + 48 * d) ×ˢ levels d s y := rfl

theorem level_size (nd : 0 ≤ d) : 2 * d ≤ volume.real (levels d s y) := by
  rw [measureReal_def,levels,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  linarith

theorem level_inside (hs : |s| ≤ d) :
    levels d s y ⊆ Icc (bottom d s γ y) (top d s γ y) := by
  have nr : 0 ≤ rise d γ := mul_nonneg (by positivity) ((abs_nonneg _).trans hs)
  obtain ⟨a,b⟩ := abs_le.mp hs
  rintro t ⟨lo,hi⟩
  unfold bottom top
  exact ⟨by linarith,by linarith⟩

theorem tube_shape (large : 40 ≤ d) (small : 196 * |γ| ≤ 1) (s y : ℝ) (j : ℕ) :
    bottom d s γ y + 2 ≤ top d s γ y ∧
    4 * |γ| * (top d s γ y - bottom d s γ y) ≤ d ∧
    center d j - 48 * d + 2 * d + 3 ≤ center d j + 48 * d := by
  have nd : 0 ≤ d := by linarith
  obtain ⟨lo,hi⟩ := rise_bounds nd small
  unfold bottom top
  refine ⟨by linarith,?_,by linarith⟩
  have height : top d s γ y - bottom d s γ y ≤ 8 * d := by unfold top bottom; linarith
  apply (mul_le_mul_of_nonneg_left height (by positivity : 0 ≤ 4 * |γ|)).trans
  unfold rise at hi
  linarith [mul_nonneg (abs_nonneg γ) nd]

theorem patch_sub (hs : |s| ≤ d) :
    (patch d s γ j y).outer ⊆ tube d s γ j y := by
  have nd := (abs_nonneg _).trans hs
  have nr : 0 ≤ rise d γ := by unfold rise; positivity
  rw [tube_eq]
  intro p hp
  obtain ⟨a,b⟩ := abs_le.mp hs
  simp only [patch,panelPatch,panel,mem_prod,mem_Icc] at hp ⊢
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hp
  constructor <;> constructor <;> linarith

theorem patch_fits (large : 40 ≤ d) (hs : |s| ≤ d) (small : 196 * |γ| ≤ 1)
    (shift : r ≤ d / 4) (height : halfHeight γ ≤ d / 4)
    (board : tube d s γ j y ⊆ rect L L) :
    (patch d s γ j y).Fits L γ (98 * d) r := by
  have nd := (abs_nonneg _).trans hs
  refine panel_fits (by positivity) nd (by linarith) shift height ?_ ?_
    ((patch_sub hs).trans board)
  · rw [max_eq_left (by linarith : d ≤ 48 * d)]
    linarith
  rw [max_eq_left (by linarith : d ≤ 48 * d)]
  linarith only [mul_le_mul_of_nonneg_right small nd,nd]

theorem tube_extent (hs : |s| ≤ d) (small : 196 * |γ| ≤ 1)
    {z : Point} (mem : z ∈ tube d s γ j y) :
    |z.1 - center d j| ≤ 49 * d ∧ |z.2 - y| ≤ 7 * d := by
  rw [tube_eq,mem_panel] at mem
  refine ⟨mem.1,?_⟩
  have dy : |z.2 - (y + 3 * s)| ≤ 3 * d + rise d γ := mem.2
  have u := (rise_bounds ((abs_nonneg _).trans hs) small).2
  rw [abs_le] at hs dy ⊢
  constructor <;> linarith

theorem mask_inside (nd : 0 ≤ d) :
    mask d j ⊆ Icc (center d j - 48 * d + d) (center d j + 48 * d - d) := by
  rintro t ⟨l,u⟩
  unfold center
  exact ⟨by linarith,by linarith⟩

theorem slope {v : Point → ℝ} (G : TransverseFlow v r) (slow : ∀ z, |v z| ≤ 4 * |γ|)
    (a : ℝ) {t : ℝ} (near : |t - center d j| ≤ 49 * d) :
    |G.position t a - G.position (center d j) a| ≤ rise d γ := by
  apply (CoverGrid.travel G (by positivity) slow _ _ _).trans
  exact (mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ 4 * |γ|)).trans_eq
    (by unfold rise; ring)

theorem mask_end {v : Point → ℝ} (G : TransverseFlow v r) (slow : ∀ z, |v z| ≤ 4 * |γ|)
    (hs : |s| ≤ d) (a : ℝ) {t : ℝ} (ht : t ∈ mask d j) :
    onLeaf G a t ∈ tube d s γ j (G.position (center d j) a) := by
  have nd := (abs_nonneg _).trans hs
  have h := mask_inside nd ht
  have near : |t - center d j| ≤ 49 * d := abs_le.mpr
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have travel := abs_le.mp (slope G slow a near)
  rw [tube_eq,mem_panel]
  refine ⟨near,?_⟩
  change |G.position t a - _| ≤ _
  rw [abs_le] at hs ⊢
  constructor <;> linarith

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
