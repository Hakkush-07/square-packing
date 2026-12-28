module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RestrictReading
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The half-plane on the side of the exchanged principal interval -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real Spans.Joint

def timeBuffer (c D : ℝ) := {z : Point | |z.2 - c| ≤ D}

/-- The cut is made one flight inside the available buffer. It retains
the entire swept region. A short extension of the opposite span is
still invisible to all flights starting or ending on the retained side. -/
theorem sweep_cut {v : Point → ℝ} {s x w c y l u D V σ m : ℝ} (F : TransverseFlow v s)
    (step : 0 < w) (room : w ≤ D) (orient : |σ| = 1) (travel : ∀ t z, |F.position t z - z| ≤ V)
    (apart : ∀ z ∈ Icc l u, D + 2 * V ≤ σ * (z - c))
    (margin : m + (3 * x ^ 2 + 7) + 2 * w < D)
    {j : Bool} {Y : Set Point} (side : ∀ z ∈ Y, σ * (z.2 - c) ≤ m) :
    ∃ U : Set Point, MeasurableSet U ∧ Swept F y l u U ∧
      (∀ a b : Point, |a.2 - b.2| ≤ w → a ∈ U → b ∉ U → a ∈ timeBuffer c D) ∧
      ∀ z : Point, (axis j).physical z ∈ testMargin x j Y →
        ∀ a : Point, |a.2 - z.2| ≤ w → a ∉ U := by
  let U := {z : Point | D - w ≤ σ * (z.2 - c)}
  have iso (a b : ℝ) : |σ * (a - c) - σ * (b - c)| = |a - b| := by
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,orient,one_mul]
  have cover (a b : ℝ) (R : ℝ) (h : |a - b| ≤ R) :
      σ * (a - c) - σ * (b - c) ≤ R := (le_abs_self _).trans ((iso a b).trans_le h)
  refine ⟨U,measurableSet_le measurable_const
    (measurable_const.mul (measurable_snd.sub measurable_const)),?_,?_,?_⟩
  · intro z hz t
    change D - w ≤ σ * (move F y t z - c)
    let a := F.label (z,y)
    have hy : F.position y a = z := F.position_label (z,y)
    have bound : |z - move F y t z| ≤ 2 * V := by
      have h := travel y a
      rw [hy] at h
      have k := travel t a
      change |z - F.position t a| ≤ 2 * V
      linarith [abs_sub_le z a (F.position t a),abs_sub_comm a (F.position t a)]
    linarith [cover _ _ _ bound,apart z hz]
  · intro a b h ha hb
    change D - w ≤ σ * (a.2 - c) at ha
    change ¬ D - w ≤ σ * (b.2 - c) at hb
    change |a.2 - c| ≤ D
    rw [← one_mul |a.2 - c|,← orient,← abs_mul,abs_le]
    constructor <;> linarith [cover _ _ _ h]
  intro z hz a near ha
  change D - w ≤ σ * (a.2 - c) at ha
  obtain ⟨b,hb,close⟩ := near_test hz
  rw [(axis j).physical.isometry.dist_eq,Prod.dist_eq,max_le_iff,
    Real.dist_eq,Real.dist_eq] at close
  linarith [cover _ _ _ near,cover _ _ _ close.2,side b hb]

end SquarePacking.WastedSpace.SharpWaste.Gap
