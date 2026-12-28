module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlatLabels
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area of omitted horizontal paths inside a return tube -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace TraceGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {d h y a β shift : ℝ} {j : ℕ} {U : Set ℝ}

theorem near_leaf (slow : ∀ z, |w z| ≤ 4 * |β|) (dir : |shift| ≤ d)
    (small : 196 * |β| ≤ 1) {z : Point}
    (hz : z ∈ tube d shift β j (G.position (center d j) a)) :
    |z.2 - G.position z.1 a| ≤ 8 * d := by
  obtain ⟨near,close⟩ := tube_extent dir small hz
  have dist := (slope G slow a near).trans (rise_bounds ((abs_nonneg _).trans dir) small).2
  rw [abs_le] at dist close ⊢
  constructor <;> linarith

/-- A local flight test controls the physical length of the omitted
paths on every vertical section, even at the sides of a return tube. -/
theorem omitted_area {L R A B e : ℝ} (slow : ∀ z, |w z| ≤ 4 * |β|)
    (dir : |shift| ≤ d) (small : 196 * |β| ≤ 1) (near : 8 * d ≤ h)
    (test : FlightTest F G R y h A B e U a) (board : Icc 0 L ⊆ Icc r R)
    {E : Set Point} (me : MeasurableSet E) (out : ∀ z ∈ E, G.label z.swap ∈ U)
    (sub : E ⊆ tube d shift β j (G.position (center d j) (G.label (a, y))))
    (box : E ⊆ rect L L) :
    volume E ≤ ENNReal.ofReal (98 * d) * (ENNReal.ofReal e + ENNReal.ofReal B) := by
  let I := Icc (center d j - 49 * d) (center d j + 49 * d)
  let c := G.label (a, y)
  let m := ENNReal.ofReal e + ENNReal.ofReal B
  have fiber (t : ℝ) : volume (Prod.mk t ⁻¹' E) ≤ I.indicator (fun _ => m) t := by
    by_cases hit : (Prod.mk t ⁻¹' E).Nonempty
    · obtain ⟨u,hu⟩ := hit
      have close : |t - center d j| ≤ 49 * d := (tube_extent dir small (sub hu)).1
      have inside : t ∈ I := by
        rw [abs_le] at close
        exact ⟨by linarith [close.1],by linarith [close.2]⟩
      rw [indicator_of_mem inside]
      apply le_trans _ (test.1 t (board (box hu).1))
      apply measure_mono
      intro z hz
      have dist : |z - G.position t c| ≤ h := (near_leaf slow dir small (sub hz)).trans near
      rw [abs_le] at dist
      exact ⟨⟨_,out (t,z) hz,G.position_label (z,t)⟩,
        by linarith [dist.1],by linarith [dist.2]⟩
    rw [not_nonempty_iff_eq_empty.mp hit,measure_empty]
    exact zero_le
  rw [Measure.volume_eq_prod,Measure.prod_apply me]
  apply (lintegral_mono fiber).trans
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Icc),setLIntegral_const,
    Real.volume_Icc,show center d j + 49 * d - (center d j - 49 * d) = 98 * d by ring,mul_comm]

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
