module

public import SquarePacking.WastedSpace.SharpWaste.Charging.IntervalCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Material windows used in the common estimate

The support width D is measured from the wall.  M is the actual
integral of the weight.  The floor is in integrated units.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

/-- A moving window. The defaults are the packing velocity and section
angle. The transport and return estimates also apply to the fields of
a cover. Packing-specific readiness still uses the default fields. -/
structure Tube {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ)
    (velField : Point → ℝ := capVelocity tile δ)
    (reading : TransportDirection → Point → ℝ := sectionAngle tile δ) where
  d : TransportDirection
  anchor : ℝ
  F : TransverseFlow (d.sectionVelocity velField) anchor
  a : ℝ
  b : ℝ
  l : ℝ
  r : ℝ
  w : ℝ → ℝ
  D : ℝ
  M : ℝ
  L : ℝ
  slope : ℝ
  floor : ℝ
  transform : ℝ → ℝ

structure Work where
  centers : Finset ℝ
  first : ℝ
  last : ℝ

def Work.kept (R : Work) := included R.centers R.first R.last

variable {ι : Type*} {tile : ι → UnitSquare} {δ ρ η κ : ℝ}

namespace Tube

section
variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
    (Q : Tube tile δ velField reading) (R : Work)

def region := workingRegion Q.F Q.a Q.b Q.l Q.r

def width (t : ℝ) := Q.F.position t Q.b - Q.F.position t Q.a

def mean := wallMean Q.F Q.a Q.w Q.D Q.M (reading Q.d)

def discrepancy (t : ℝ) := |Q.mean t - Q.slope|

def clipped (t : ℝ) := cut (Q.floor / Q.M) (patched R.centers Q.discrepancy t)

def value := profile R.centers Q.discrepancy Q.transform Q.M Q.floor

def total := variation Q.M (Q.value R) R.first R.last

def slabValue (t : ℝ) := slabCost Q.discrepancy Q.transform Q.M Q.floor t

end

variable (Q : Tube tile δ) (R : Work)

def phaseCost (t : ℝ) (q : ℂ) :=
  ∫ x in Icc (Q.F.position t Q.a) (Q.F.position t Q.b),
    sectionError (phaseSection tile Q.d t) q Q.slope x

def budget := Restart.swept Q.F (windowDensity tile ∘ Q.d.physical) Q.a Q.b Q.l Q.r

def tilt (C : ℝ) :=
  2 * anchorTilt tile δ Q.d Q.a Q.b Q.anchor + C * Q.budget

def seeds (ρ : ℝ) := heights Q.F (transverse tile Q.d 1) (level tile Q.d) Q.a Q.b Q.l Q.r ρ

def runs (ρ B t : ℝ) :=
  let X := transverse tile Q.d 1
  let Y := level tile Q.d
  let u := Q.F.position t Q.a + 2
  let z := Q.F.position t Q.b - 2
  ∃ i j σ, Seed X Y i j u z t ρ σ ∧
    Persistence X Y (fun k => (tile k).inclination) i j u z t ρ σ B

structure Basic (Q : Tube tile δ) : Prop where
  order : Q.a ≤ Q.b
  time : Q.l + 2 ≤ Q.r
  anchor : Q.anchor ∈ Icc Q.l Q.r
  weight : Padded Q.w Q.D Q.M Q.L
  wide : 12 ≤ Q.D
  room : ∀ t ∈ Icc Q.l Q.r, Q.D ≤ Q.width t
  slow : ∀ t ∈ Icc Q.l Q.r, Q.width t * |Q.slope| ≤ 1 / 8
  floor : 0 ≤ Q.floor
  contract : ∀ x y, |Q.transform x - Q.transform y| ≤ |x - y|

structure Ready (Q : Tube tile δ) (R : Work) (ρ η κ B H : ℝ) : Prop extends Q.Basic where
  start : Q.l + 1 ≤ R.first
  stop : R.last ≤ Q.r - 2
  timeOrder : R.first ≤ R.last
  left : outside R.centers R.first
  right : outside R.centers R.last
  slabs : Slabs (Q.seeds ρ) B R.centers
  cont : ∀ t ∈ R.centers, Q.runs ρ B t
  flat : ∀ p ∈ sweptRegion Q.F Q.a Q.b Q.l Q.r, ∀ i,
    p ∈ (Q.d.sectionTile (tile i)).closedTile → (tile i).inclination ≤ η / 64
  phase : ∀ t ∈ Icc Q.l Q.r, ∃ q : ℂ, ‖q‖ = 1 ∧ Q.phaseCost t q ≤ H
  tiny : 2 * B ≤ η / 64
  capped : 2 * B ≤ δ
  accuracy : affordable B Q.L H Q.D Q.slope δ ρ κ Q.floor

variable {v : Point → ℝ} {reading : TransportDirection → Point → ℝ}
    (T : Tube tile δ v reading)

theorem measurable : MeasurableSet T.region :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      ((measurableSet_lt ((T.F.continuous_trajectory T.a).measurable.comp measurable_snd)
        measurable_fst).inter (measurableSet_lt measurable_fst
          ((T.F.continuous_trajectory T.b).measurable.comp measurable_snd))))

theorem bounded : ∃ C, ∀ p ∈ T.region, ‖p‖ ≤ C := by
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc T.l T.r) (T.F.continuous_trajectory T.a).continuousOn
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc T.l T.r) (T.F.continuous_trajectory T.b).continuousOn
  refine ⟨max (max A B) (max |T.l| |T.r|),?_⟩
  rintro p ⟨l,r,u,v⟩
  have i : p.2 ∈ Icc T.l T.r := ⟨l.le,r.le⟩
  have a := ha _ i
  have b := hb _ i
  rw [Real.norm_eq_abs] at a b
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le_max
  · exact abs_le.mpr ⟨by linarith [abs_le.mp a,le_max_left A B],
      by linarith [abs_le.mp b,le_max_right A B]⟩
  exact abs_le.mpr ⟨by linarith [abs_le.mp (le_max_left |T.l| |T.r|)],
    by linarith [abs_le.mp (le_max_right |T.l| |T.r|)]⟩

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
