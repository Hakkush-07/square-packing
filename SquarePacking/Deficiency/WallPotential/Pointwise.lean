module

public import SquarePacking.Deficiency.WallEndpoints.Potential
public import SquarePacking.WastedSpace.SharpWaste.Spans.CapLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Majorizing the endpoint potential by a truncated tilt

Only the excess over the local tilt needs the translation error.
For the total potential, keep the saving from the positive floor. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPotential

open WastedSpace.SharpWaste

open PhysicalWindows Spans Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ U D m e ξ M cap s : ℝ}
    {w : ℝ → ℝ} {d : TransportDirection} {z : Point}

private theorem scalar {p b g c x : ℝ} (pc : 0 < c) (nb : 0 ≤ b) (ng : 0 ≤ g)
    (h : p ≤ min cap (cut c x)) (avg : x ≤ g + b) (scale : cap + c ≤ s ^ 2) :
    max (p - g) 0 ≤ b ∧ p ≤ b + c⁻¹ * min g (s ^ 2) ^ 2 := by
  have up := (le_min_iff.mp h).2
  have top := (le_min_iff.mp h).1
  rw [cut] at up
  refine ⟨max_le (by rcases le_max_iff.mp up with f|f <;> linarith) nb, ?_⟩
  rw [inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ pc]
  rcases le_total g (s ^ 2) with low|high
  · rw [min_eq_left low]
    rcases le_max_iff.mp up with f|f
    · nlinarith [sq_nonneg (g-c)]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) pc.le).trans (sq_nonneg _)
  rw [min_eq_right high]
  nlinarith [sq_nonneg (s^2-c)]

theorem pointwise
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (pu : 0 < U) (pm : 0 < m) (pe : 0 < e)
    (px : 0 < ξ) (pM : 0 < M) (pc : 0 ≤ cap) (scale : cap + ξ * e ≤ s ^ 2)
    (weight : SectionWeight w D (U * m)) (short : D ≤ U)
    {v : Point → ℝ≥0∞} (lines : Controlled (magnitude tile δ d) v) (z : Point) :
    let g := magnitude tile δ d z
    let f := endpoint tile δ w U D m ξ (e * U) M cap d z
    let err := lineError v U z.1 z.2
    ENNReal.ofReal (max (f - g) 0) ≤ err ∧
      ENNReal.ofReal f ≤ err + ENNReal.ofReal ((ξ * e)⁻¹) *
        ENNReal.ofReal (min g (s ^ 2) ^ 2) := by
  intro g f err
  by_cases fin : err = ∞
  · simp [fin]
  let G := fun x => sectionAngle tile δ d (z.1 + x,z.2)
  have cg : Continuous G := (sectionAngle_smooth hd hp d).continuous.comp
    ((continuous_const.add continuous_id).prodMk continuous_const)
  have avg : |weightedMean w D (U * m) G| ≤ g + err.toReal := by
    rw [← sub_zero (weightedMean ..)]
    apply weight.error cg
    intro x hx
    rw [sub_zero]
    have small : |G x| ≤ magnitude tile δ d (z.1+x,z.2) := by
      unfold G
      rw [sectionAngle,abs_mul,
        show |-d.sign| = 1 by cases d <;> norm_num [TransportDirection.sign],one_mul]
      exact Complex.abs_re_le_norm (capField tile δ _)
    have near : |z.1+x-z.1| ≤ U := by
      rw [add_sub_cancel_left,abs_of_nonneg hx.1]
      exact hx.2.trans short
    have k := ENNReal.toReal_mono fin ((lines z.1 (z.1+x) z.2).trans (in_line near))
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at k
    change |magnitude tile δ d (z.1+x,z.2) - g| ≤ err.toReal at k
    linarith [(abs_le.mp k).2]
  have top : f ≤ min cap (cut (ξ * e) |weightedMean w D (U * m) G|) :=
    (WallEndpoints.endpoint_bound pu pm pe px.le pM pc).2
  obtain ⟨excess,all⟩ := scalar (by positivity : 0 < ξ * e) ENNReal.toReal_nonneg
    (show 0 ≤ g from norm_nonneg _) top avg scale
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (ξ * e)⁻¹),
    ← ENNReal.ofReal_toReal fin,← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal excess, ENNReal.ofReal_le_ofReal all⟩

end SquarePacking.Deficiency.WallPotential
