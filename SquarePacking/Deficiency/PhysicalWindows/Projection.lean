module

public import SquarePacking.Deficiency.PhysicalWindows.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform estimate for the short slope -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

open scoped ComplexConjugate

theorem rotate (a x z : ℂ) (unit : ‖z‖ = 1) : project (a * z) (x * z) = project a x := by
  rw [project, project, map_mul, show conj a * conj z * (x * z) = conj a * x * (conj z * z)
    by ring, Complex.conj_mul', unit]
  simp

theorem projection_error (a b x y : ℂ) (ha : ‖a‖ ≤ 1) :
    |project a x - project b y| ≤ ‖x - y‖ + ‖a - b‖ * ‖y‖ := by
  have eq : project a x - project b y = project a (x - y) + project (a - b) y := by
    simp only [project, map_sub, mul_sub, sub_mul, Complex.sub_im]
    ring
  rw [eq]
  exact (abs_add_le ..).trans (add_le_add
    ((project_bound ..).trans (mul_le_of_le_one_left (norm_nonneg _) ha)) (project_bound ..))

theorem Test.mean_bound {g : ℝ → ℝ} {U V : ℝ} (W : Test g Q.D U V)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (data : Q.Basic)
    (width : Q.b - Q.a = U) :
    ‖average g Q.M (signal Q Q.anchor)‖ ≤ U * V / Q.M := by
  obtain ⟨_, _, flow⟩ := packing_flow
  obtain ⟨_, eq⟩ := W.pull hd (flow tile hd hp hs Q.d).1 (data.room _ data.anchor)
  rw [ShortSlope.average, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos data.weight.pos, eq]
  apply div_le_div_of_nonneg_right _ data.weight.pos.le
  have int : IntegrableOn (fun _ : ℝ => V) (Icc Q.a Q.b) :=
    integrableOn_const measure_Icc_lt_top.ne
  apply le_trans _ (show (∫ _ in Icc Q.a Q.b, V) = U * V by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr data.order), width]).le
  apply norm_integral_le_of_norm_le int
  exact ae_of_all _ fun x => by
    simp only [Q.F.jacobian_initial, Complex.ofReal_one, one_mul, sample,
      norm_mul, norm_phaseSection, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact W.size _

structure Smooth (Q : Tube tile δ) (U V : ℝ) : Prop where
  ratio : U ≤ V * Q.M
  weight : Test Q.w Q.D U V
  derivative : Test (fun z => -deriv Q.w z) Q.D U (V / U)

def reference (Q : Tube tile δ) := along Q (fun _ => 1)

theorem reference_eq (Q : Tube tile δ) (t : ℝ) :
    reference Q t = slope Q.w Q.M (signal Q t) := by
  unfold reference along field
  congr 1
  funext z
  simp only [sectionTrace, signal, Complex.ofReal_one, one_mul]

theorem slope_change :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ {ι : Type} {tile : ι → UnitSquare} {δ U V : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ slopeCutoffAngle → Q.Basic → 0 < U → Q.b - Q.a = U →
      0 < V → Smooth Q U V → Q.tilt A ≤ δ / 2 →
      ∀ t ∈ Icc Q.l Q.r, Q.M * |reference Q t - reference Q Q.anchor| ≤
        (1 + V ^ 2) * V * C * (1 / U + Q.tilt A) * Q.budget := by
  obtain ⟨C, A, pc, pa, transport⟩ := moments
  refine ⟨C, A, pc, pa, ?_⟩
  intro ι tile δ U V Q hd hp hs data pu width pv smooth low t ht
  have pm := data.weight.pos
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let z := gridPhase (drift Q t Q.a)
  let g := fun x => -deriv Q.w x
  let B := C * (1 + U * Q.tilt A) * Q.budget
  have cmp {f : ℝ → ℝ} {X : ℝ} (test : Test f Q.D U X) (px : 0 ≤ X) :
      ‖average f Q.M (signal Q t) * z - average f Q.M (signal Q Q.anchor)‖ ≤ X * B / Q.M := by
    rw [ShortSlope.average, ShortSlope.average, div_mul_eq_mul_div, ← sub_div, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos pm]
    exact div_le_div_of_nonneg_right (transport Q hd hp hs data pu width low t ht test px) pm.le
  have w := cmp smooth.weight pv.le
  have d := cmp smooth.derivative (by positivity)
  have init : ‖average g Q.M (signal Q Q.anchor)‖ ≤ V ^ 2 / U := by
    apply (smooth.derivative.mean_bound hd hp hs' data width).trans
    rw [mul_div_cancel₀ _ pu.ne', div_le_div_iff₀ pm pu]
    nlinarith only [mul_le_mul_of_nonneg_left smooth.ratio pv.le]
  have unit : ‖z‖ = 1 := norm_gridPhase _
  rw [reference_eq, reference_eq, ShortSlope.slope, ShortSlope.slope, ← rotate _ _ z unit]
  have h : ‖average Q.w Q.M (signal Q t) * z‖ ≤ 1 := by
    rw [norm_mul, unit, mul_one]
    exact (trace_signal hd _ _).norm_mean data.weight
  apply (mul_le_mul_of_nonneg_left ((projection_error _ _ _ _ h).trans
    (add_le_add d (mul_le_mul w init (norm_nonneg _) ((norm_nonneg _).trans w)))) pm.le).trans_eq
  unfold B
  field_simp

end SquarePacking.Deficiency.PhysicalWindows
