module

public import SquarePacking.Deficiency.PhysicalWindows.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measurability of the actual translated endpoint samples -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

/-- Use one global flow on each axis. Rebasing is defined for every
point of the plane before the choice of an offset lattice. -/
abbrev Flows (tile : ι → UnitSquare) (δ s : ℝ) :=
  ∀ d : TransportDirection, TransverseFlow (d.sectionVelocity (capVelocity tile δ)) s

def family {s : ℝ} (F : Flows tile δ s) (w : ℝ → ℝ) (U H D m L ξ b : ℝ)
    (d : TransportDirection) (z : Point) :=
  step tile δ d z (rebase (F d) z.2) w U H D m L ξ b

def endpoint (tile : ι → UnitSquare) (δ : ℝ) (w : ℝ → ℝ)
    (U D m ξ b M cap : ℝ) (d : TransportDirection) (z : Point) :=
  potential cap (m * ξ * b / (U * m))
    (weightedMean w D (U * m) fun x => sectionAngle tile δ d (z.1 + x, z.2))
    (field tile δ d (fun _ => 1) w (U * m) z)
    (anchorTilt tile δ d z.1 (z.1 + U) z.2 / (U * M))

theorem endpoint_measurable (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {w : ℝ → ℝ} (cw : ContDiff ℝ 1 w)
    (U D m ξ b M cap : ℝ) (d : TransportDirection) :
    Measurable (endpoint tile δ w U D m ξ b M cap d) := by
  let X := fun p : Point × ℝ => (p.1.1 + p.2, p.1.2)
  have mx : Measurable X := (measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd
  let G := sectionAngle tile δ d
  have mh : Measurable (fun z : Point =>
      weightedMean w D (U * m) fun x => G (z.1 + x, z.2)) := by
    have h : Measurable (fun p : Point × ℝ => w p.2 * G (X p)) :=
      (cw.continuous.measurable.comp measurable_snd).mul
        ((sectionAngle_smooth hd hp d).continuous.measurable.comp mx)
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc 0 D))).measurable.div_const _
  have ma : Measurable (fun z : Point => anchorTilt tile δ d z.1 (z.1 + U) z.2) := by
    let g := fun p : Point × ℝ => ‖capField tile δ (d.physical (p.2, p.1.2))‖
    have mg : Measurable g := ((field_regular hd hp hs).1.measurable.comp
      (d.physical.continuous.measurable.comp
        (measurable_snd.prodMk measurable_fst.snd))).norm
    let E := {p : Point × ℝ | p.2 ∈ Icc p.1.1 (p.1.1 + U)}
    have me : MeasurableSet E := (measurableSet_le measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.fst.add measurable_const))
    have eq (z : Point) : anchorTilt tile δ d z.1 (z.1 + U) z.2 =
        ∫ y, E.indicator g (z, y) := by
      rw [anchorTilt, ← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (ae_of_all _ fun y => by
        change (Icc z.1 (z.1 + U)).indicator _ y = E.indicator g (z, y)
        by_cases a : y ∈ Icc z.1 (z.1 + U)
        · rw [indicator_of_mem a, indicator_of_mem (show (z, y) ∈ E from a)]
        rw [indicator_of_notMem a, indicator_of_notMem (show (z, y) ∉ E from a)])
    simp_rw [eq]
    exact ((mg.indicator me).stronglyMeasurable.integral_prod_right').measurable
  let Z := fun z : Point => sectionTrace tile δ d (fun _ => 1) z.1 z.2
  have mz : Measurable (fun p : Point × ℝ => Z p.1 p.2) := by
    simp only [Z, sectionTrace, Complex.ofReal_one, one_mul]
    exact (measurable_axialPhase (sections_disjoint hd d)).comp mx
  have mm (f : ℝ → ℝ) (hf : Measurable f) :
      Measurable (fun z => ShortSlope.average f (U * m) (Z z)) := by
    have h := ((hf.comp (measurable_snd (α := Point))).complex_ofReal.mul mz)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _
  have ms : Measurable (field tile δ d (fun _ => 1) w (U * m)) := by
    have a := mm w cw.continuous.measurable
    have b := mm _ (cw.continuous_deriv le_rfl).measurable.neg
    exact (Complex.measurable_im.comp ((continuous_star.measurable.comp a).mul b)).div_const _
  exact (((((continuous_abs.measurable.comp ms).min measurable_const).sub
    (((continuous_abs.measurable.comp (mh.sub ms)).sub measurable_const).max measurable_const)).sub
      measurable_const).sub (ma.div_const _)).max measurable_const

/-- The endpoint map does not depend on the offset lattice. -/
def advance {s : ℝ} (F : Flows tile δ s) (d : TransportDirection) (H : ℝ) (z : Point) : Point :=
  ((F d).position (z.2 + H) ((F d).label z), z.2 + H)

def changeAt (Q : Tube tile δ) (M cap : ℝ) :=
  ENNReal.ofReal |value Q (reference Q) M cap Q.r - value Q (reference Q) M cap Q.l|

theorem change_eq {s : ℝ} (F : Flows tile δ s)
    (w : ℝ → ℝ) (U H D m L ξ b M cap : ℝ) (d : TransportDirection) (z : Point) :
    let f := endpoint tile δ w U D m ξ b M cap d
    changeAt (family F w U H D m L ξ b d z) M cap =
      ENNReal.ofReal |f (advance F d H z) - f z| := by
  intro f
  simp only [changeAt, value, reference, ShortSlope.along, Tube.mean, wallMean, penalty,
    translated, family, step, add_sub_cancel_left, TransverseFlow.initial]
  rfl

theorem change_measurable (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {s : ℝ} (F : Flows tile δ s)
    {w : ℝ → ℝ} (cw : ContDiff ℝ 1 w) (U H D m L ξ b M cap : ℝ) (d : TransportDirection) :
    Measurable (fun z => changeAt (family F w U H D m L ξ b d z) M cap) := by
  obtain ⟨_, _, flow⟩ := packing_flow
  have cv := (flow tile hd hp hs d).1
  have cl : Continuous (F d).label := continuous_iff_continuousAt.mpr
    fun p => ((F d).hasFDerivAt_label cv p).continuousAt
  let f := endpoint tile δ w U D m ξ b M cap d
  have ct : Continuous (advance F d H) := ((F d).continuous_position.comp
    ((continuous_snd.add continuous_const).prodMk cl)).prodMk (continuous_snd.add continuous_const)
  have mf : Measurable f := endpoint_measurable hd hp hs cw ..
  simp_rw [change_eq]
  exact ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((mf.comp ct.measurable).sub mf))

theorem charge_measurable (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {s : ℝ} (F : Flows tile δ s)
    {w : ℝ → ℝ} (cw : ContDiff ℝ 1 w) (U H D m L ξ b M cap : ℝ) (d : TransportDirection) :
    Measurable (fun z => charge (family F w U H D m L ξ b d z) M cap) := by
  have mass : Measurable (fun _ : Point => ENNReal.ofReal (U * m)) := measurable_const
  exact mass.mul (change_measurable hd hp hs F cw U H D m L ξ b M cap d)

end SquarePacking.Deficiency.PhysicalWindows
