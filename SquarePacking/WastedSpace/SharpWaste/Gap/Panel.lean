module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PatchFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting a single rotated rectangle to an axis-aligned target -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- Board coordinates, with separate horizontal and vertical half-lengths. -/
def panel (z : Point) (x y : ℝ) :=
  Icc (z.1 - x) (z.1 + x) ×ˢ Icc (z.2 - y) (z.2 + y)

variable {z w : Point} {x y m γ L R r : ℝ}

theorem mem_panel : w ∈ panel z x y ↔ |w.1 - z.1| ≤ x ∧ |w.2 - z.2| ≤ y := by
  simp only [panel,mem_prod,mem_Icc,abs_le]
  constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> constructor <;> constructor <;> linarith

private theorem panel_loss {u v : ℝ} (hu : |u| ≤ x) (hv : |v| ≤ y)
    (cost : |γ| * y ≤ m) :
    |u * cos γ| + |v * sin γ| ≤ x + m := by
  rw [abs_mul,abs_mul,mul_comm |v|]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hu)
    ((mul_le_mul abs_sin_le_abs hv (abs_nonneg _) (abs_nonneg _)).trans cost)

theorem turn_panel (mem : w ∈ panel z x y) (hx : |γ| * x ≤ m) (hy : |γ| * y ≤ m) :
    (highFrame γ).coord w ∈ panel ((highFrame γ).coord z) (x + m) (y + m) := by
  obtain ⟨a,b⟩ := mem_panel.mp mem
  rw [mem_panel]
  simp only [highFrame,UnitSquare.coord,Prod.fst_zero,Prod.snd_zero,sub_zero]
  constructor
  · rw [show w.1 * cos γ + w.2 * sin γ - (z.1 * cos γ + z.2 * sin γ) =
      (w.1 - z.1) * cos γ + (w.2 - z.2) * sin γ by ring]
    exact (abs_add_le ..).trans (panel_loss a b hy)
  rw [show -w.1 * sin γ + w.2 * cos γ - (-z.1 * sin γ + z.2 * cos γ) =
    (w.2 - z.2) * cos γ - (w.1 - z.1) * sin γ by ring]
  exact (abs_sub ..).trans (panel_loss b a hx)

theorem unturn_panel (mem : (highFrame γ).coord w ∈ panel ((highFrame γ).coord z) x y)
    (hx : |γ| * x ≤ m) (hy : |γ| * y ≤ m) : w ∈ panel z (x + m) (y + m) := by
  obtain ⟨a,b⟩ := mem_panel.mp mem
  let F := highFrame γ
  have hit : unturn γ (F.coord w) ∈ panel (unturn γ (F.coord z)) (x + m) (y + m) := by
    rw [mem_panel]
    simp only [unturn,UnitSquare.verticalLine,highFrame,Prod.fst_zero,Prod.snd_zero,zero_add]
    constructor
    · rw [show (F.coord w).1 * cos γ - (F.coord w).2 * sin γ -
        ((F.coord z).1 * cos γ - (F.coord z).2 * sin γ) =
        ((F.coord w).1 - (F.coord z).1) * cos γ - ((F.coord w).2 - (F.coord z).2) * sin γ
        by ring]
      exact (abs_sub ..).trans (panel_loss a b hy)
    rw [show (F.coord w).1 * sin γ + (F.coord w).2 * cos γ -
      ((F.coord z).1 * sin γ + (F.coord z).2 * cos γ) =
      ((F.coord w).2 - (F.coord z).2) * cos γ + ((F.coord w).1 - (F.coord z).1) * sin γ
      by ring]
    exact (abs_add_le ..).trans (panel_loss b a hx)
  simpa only [F,unturn_coord] using hit

def panelPatch (z : Point) (x y m γ : ℝ) : PhasePatch :=
  let p := (highFrame γ).coord z
  ⟨panel z x y,panel z (x + 3 * m) (y + 3 * m),
    p.1 - (x + m),p.1 + (x + m),p.2 - (y + m),p.2 + (y + m)⟩

/-- One phase suffices on the whole inner panel. The margins absorb
the rotation in both directions, the disk test and the shifts of center. -/
theorem panel_fits (nx : 0 ≤ x) (ny : 0 ≤ y) (margin : 10 ≤ m)
    (move : r ≤ m) (step : halfHeight γ ≤ m)
    (size : 2 * (max x y + m) ≤ R) (tilt : |γ| * (max x y + 2 * m) ≤ m)
    (board : panel z (x + 3 * m) (y + 3 * m) ⊆ rect L L) :
    (panelPatch z x y m γ).Fits L γ R r := by
  have a := le_max_left x y
  have b := le_max_right x y
  have loss (s : ℝ) (h : s ≤ max x y + 2 * m) : |γ| * s ≤ m :=
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans tilt
  refine ⟨?_,?_,?_,?_,?_,?_,measurableSet_Icc.prod measurableSet_Icc,board⟩
  · simp only [panelPatch]; linarith
  · simp only [panelPatch]; linarith
  · simp only [panelPatch,max_le_iff]; constructor <;> linarith
  · intro p hp
    exact turn_panel hp (loss x (by linarith)) (loss y (by linarith))
  · intro p hp
    have mem : (highFrame γ).coord p ∈
        panel ((highFrame γ).coord z) (x + 2 * m) (y + 2 * m) := by
      simp only [PhasePatch.padded,panelPatch,region,mem_preimage,mem_prod,mem_Icc] at hp
      simp only [panel,mem_prod,mem_Icc]
      obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hp
      constructor <;> constructor <;> linarith
    change p ∈ panel z (x + 3 * m) (y + 3 * m)
    rw [show x + 3 * m = x + 2 * m + m by ring,show y + 3 * m = y + 2 * m + m by ring]
    exact unturn_panel mem (loss _ (by linarith)) (loss _ (by linarith))
  intro p hp w hw
  have back : p ∈ panel z (x + m + m) (y + m + m) :=
    unturn_panel (γ := γ) hp (loss _ (by linarith)) (loss _ (by linarith))
  obtain ⟨c,d⟩ := mem_panel.mp back
  obtain ⟨i,j⟩ := mem_box_iff.mp hw
  apply mem_panel.mpr
  exact ⟨(abs_sub_le _ p.1 _).trans ((add_le_add i c).trans (by linarith)),
    (abs_sub_le _ p.2 _).trans ((add_le_add j d).trans (by linarith))⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
