module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceGains
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceCollars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inside the sampled interval after projection along a material path -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

namespace TraceGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {d shift a m : ℝ} {z : Point}

/-- The horizontal displacement to the observation is at most two
thirds of the vertical distance at the starting abscissa. -/
theorem projection (pair : TransversePair F G) (dir : |shift| = d)
    (loc : z.2 ∈ uIoo (G.position z.1 a) (G.position z.1 a + 9 * shift)) :
    |leafX F G a (F.label z) - z.1| ≤ 6 * d := by
  have close : |G.position z.1 a - z.2| ≤ 9 * d := by
    have lim := abs_le.mp dir.le
    rw [abs_le]
    rcases le_total 0 shift with h|h
    · rw [uIoo_of_le (by linarith : G.position z.1 a ≤ G.position z.1 a + 9 * shift)] at loc
      constructor <;> linarith [loc.1,loc.2]
    rw [uIoo_of_ge (by linarith : G.position z.1 a + 9 * shift ≤ G.position z.1 a)] at loc
    constructor <;> linarith [loc.1,loc.2]
  have along := CoverGrid.travel F (by norm_num : (0 : ℝ) ≤ 1 / 2)
    pair.slow z.2 (leafTime F G a (F.label z)) (F.label z)
  rw [pair.along,F.position_label,leafTime] at along
  have slope := CoverGrid.travel G (by norm_num : (0 : ℝ) ≤ 1 / 2)
    pair.symm.slow z.1 (leafX F G a (F.label z)) a
  linarith only [along,slope,close,abs_sub_le
    (G.position (leafX F G a (F.label z)) a) (G.position z.1 a) z.2]

/-- One occupied cell certifies a margin for the entire projected
rectangle. Only half a window length is lost on either side. -/
theorem projected_margin {j : ℕ} {x : ℝ} {A : Set ℝ}
    (pair : TransversePair F G) (dir : |shift| = d)
    (loc : z.2 ∈ uIoo (G.position z.1 a) (G.position z.1 a + 9 * shift))
    (near : |z.1 - center d j| ≤ 49 * d) (mem : x ∈ cell d j)
    (whole : Icc (x - m) (x + 64 * d + m) ⊆ A) :
    let u := leafX F G a (F.label z)
    Icc (u - (m - 32 * d)) (u + (m - 32 * d)) ⊆ A := by
  intro u
  have close : |u - z.1| ≤ 6 * d := projection pair dir loc
  have nd := (abs_nonneg _).trans dir.le
  unfold center at near
  rw [abs_le] at near close
  exact (Icc_subset_Icc (by linarith [mem.2]) (by linarith [mem.1])).trans whole

/-- The one-sided strip belongs to the preceding block for either
ordering of the observed leaves. -/
theorem toward {c : ℕ → ℝ} {i j : ℕ} {t : ℝ}
    (dir : (Monotone c ∧ shift = -d) ∨ (Antitone c ∧ shift = d))
    (nd : 0 ≤ d) (ij : i ≤ j)
    (far : 16 * d < |G.position t (c j) - G.position t (c i)|) :
    uIoo (G.position t (c j)) (G.position t (c j) + 9 * shift) ⊆
      uIoc (G.position t (c i)) (G.position t (c j)) := by
  have mono := (G.strictMono_position t).monotone
  rcases dir with ⟨up,rfl⟩|⟨down,heq⟩
  · have h := mono (up ij)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at far
    rw [uIoc_of_le h,uIoo_of_ge (by linarith :
      G.position t (c j) + 9 * -d ≤ G.position t (c j))]
    rintro u ⟨lo,hi⟩
    exact ⟨by linarith,hi.le⟩
  subst shift
  have h := mono (down ij)
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at far
  rw [uIoc_of_ge h,uIoo_of_le (by linarith :
    G.position t (c j) ≤ G.position t (c j) + 9 * d)]
  rintro u ⟨lo,hi⟩
  exact ⟨lo,by linarith⟩

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
