module

public import SquarePacking.SquareCovering.Sharp.Material
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflecting an ordered cover and its smoothed fields -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ}

def reflect (t : Fin n → UnitSquare) := fun i => (t i).swapAxes

@[simp] theorem reflect_twice (t : Fin n → UnitSquare) : reflect (reflect t) = t := by
  funext i
  simp [reflect, UnitSquare.swapAxes]

theorem reflect_cover (c : Covers t (rect L L)) : Covers (reflect t) (rect L L) := by
  intro p hp
  obtain ⟨i,h⟩ := c p.swap ⟨hp.2,hp.1⟩
  exact ⟨i,by simpa [reflect]⟩

theorem reflect_owned (t : Fin n → UnitSquare) (L : ℝ) (i : Fin n) (p : Point) :
    p ∈ owned (reflect t) L i ↔ p.swap ∈ owned t L i := by
  have sw (q : Point) : q ∈ rect L L ↔ q.swap ∈ rect L L := and_comm
  simp only [owned, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff,
    reflect, UnitSquare.closedTile_swapAxes, mem_preimage, sw p]

theorem reflect_density (t : Fin n → UnitSquare) (L R : ℝ) (p : Point) :
    density (reflect t) L R p = density t L R p.swap := by
  unfold density localMass
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : disk p R ∩ remainder (reflect t) L i =
      Prod.swap ⁻¹' (disk p.swap R ∩ remainder t L i) := by
    ext z
    simp only [remainder,mem_inter_iff,Set.mem_sdiff,mem_preimage,mem_disk_swap,reflect_owned,
      reflect,UnitSquare.closedTile_swapAxes]
  rw [localWaste,localWaste,eq]
  exact (physical_preserves .horizontal).measure_preimage_emb (physical_emb .horizontal) _

private theorem incl_swap (q : UnitSquare) : q.swapAxes.inclination = q.inclination := by
  rw [UnitSquare.inclination_eq_orientationDist, UnitSquare.inclination_eq_orientationDist]
  simp [orientationDist, orientation, UnitSquare.swapAxes]

theorem reflect_small (q : UnitSquare) (low : q.inclination < Real.pi / 4) :
    q.swapAxes.signedAngle = -q.signedAngle := by
  have ne : orientation q.angle ≠ (Real.pi : Real.Angle) := by
    intro h
    rw [← q.abs_signedAngle,UnitSquare.signedAngle,h,Real.Angle.toReal_pi,
      abs_of_pos (by positivity)] at low
    exact lt_irrefl _ low
  have idn : orientation q.swapAxes.angle = -orientation q.angle := by
    simp [orientation,UnitSquare.swapAxes]
  rw [UnitSquare.signedAngle, idn, Real.Angle.toReal_neg_eq_neg_toReal_iff.mpr ne,
    neg_div,UnitSquare.signedAngle]

theorem reflect_cap (hp : 0 < δ) (q : UnitSquare) :
    signedCap δ q.swapAxes = -signedCap δ q ∧ crossCap δ q.swapAxes = crossCap δ q := by
  have ori : ((4 * q.swapAxes.signedAngle : ℝ) : Real.Angle) =
      ((-(4 * q.signedAngle) : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_neg]
    change orientation q.swapAxes.signedAngle = -orientation q.signedAngle
    rw [UnitSquare.orientation_signedAngle,UnitSquare.orientation_signedAngle]
    simp [orientation,UnitSquare.swapAxes]
  simp only [signedCap,crossCap,incl_swap]
  split
  · next h =>
      rw [reflect_small q (by linarith [Real.pi_pos])]
      constructor
      · grind
      · rfl
  · have a := congrArg Real.Angle.sin ori
    have b := congrArg Real.Angle.cos ori
    simp only [Real.Angle.sin_coe,Real.Angle.cos_coe,Real.sin_neg,Real.cos_neg] at a b
    simp only [a,b,mul_neg,and_self]

theorem reflect_weight (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare) :
    slopeWeight δ q.swapAxes = -slopeWeight δ q := by
  have le := abs_signedCap_le (half_pos hp).le q
  have cap : |signedCap (δ/2) q| ≤ slopeCutoffAngle :=
    le.trans (by unfold slopeCutoffAngle; linarith)
  rw [slopeWeight,slopeWeight,(reflect_cap (half_pos hp) q).1,
    signedSlope_eq_tan (by rwa [abs_neg]),signedSlope_eq_tan cap,Real.tan_neg,slopeFactor,
    incl_swap,neg_mul,slopeFactor]

theorem reflect_average (t : Fin n → UnitSquare) (L : ℝ) {a : UnitSquare → ℝ} (k : ℝ)
    (ha : ∀ q, a q.swapAxes = k * a q) (p : Point) :
    average (reflect t) L a p = k * average t L a p.swap := by
  have rot (x : Point) : representative (reflect t) L x = (representative t L x.swap).swapAxes := by
    have eq : ownerAngle (reflect t) L x = -ownerAngle t L x.swap := by
      unfold ownerAngle
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases m : x ∈ owned (reflect t) L i
      · rw [indicator_of_mem m,indicator_of_mem ((reflect_owned ..).mp m)]
        rfl
      · rw [indicator_of_notMem m,indicator_of_notMem (mt (reflect_owned ..).mpr m),neg_zero]
    simp [representative,eq,UnitSquare.swapAxes]
  unfold average convolution
  rw [← (physical_preserves .horizontal).integral_comp (physical_emb .horizontal)
    (fun y => (ContinuousLinearMap.mul ℝ ℝ) (raw t L a y) (angleKernel (p.swap-y))),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change a (representative (reflect t) L x) * angleKernel (p - x) =
    k * (a (representative t L x.swap) * angleKernel (p - x).swap)
  rw [rot,ha,angleKernel_swap,mul_assoc]

theorem reflect_re (hp : 0 < δ) (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :
    (vector (reflect t) L δ p).re = -(vector t L δ p.swap).re := by
  simpa only [vector,speed,neg_one_mul] using reflect_average t L (a := signedCap δ) (-1)
    (fun q => by rw [(reflect_cap hp q).1,neg_one_mul]) p

theorem reflect_norm (hp : 0 < δ) (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :
    ‖vector (reflect t) L δ p‖ = ‖vector t L δ p.swap‖ := by
  have im : (vector (reflect t) L δ p).im = (vector t L δ p.swap).im := by
    simpa only [vector,one_mul] using reflect_average t L (a := crossCap δ) 1
      (fun q => by rw [(reflect_cap hp q).2,one_mul]) p
  have re := reflect_re hp t L p
  rw [Complex.norm_def,Complex.norm_def,Complex.normSq_apply,Complex.normSq_apply,re,im,neg_mul_neg]

theorem reflect_speed (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (t : Fin n → UnitSquare)
    (L : ℝ) (p : Point) : speed (reflect t) L δ p = -speed t L δ p.swap := by
  simpa only [vector,speed,neg_one_mul] using reflect_average t L (a := slopeWeight δ) (-1)
    (fun q => by rw [reflect_weight hp hs,neg_one_mul]) p

end SquarePacking.SquareCovering.Sharp
