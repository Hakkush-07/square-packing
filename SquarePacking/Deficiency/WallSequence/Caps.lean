module

public import SquarePacking.Deficiency.WallSequence.Height
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the middle band on the chosen wall -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

variable {c : ℝ}

namespace Board

variable (p : Board c) (i : Fin 4)

def level : ℝ → ℝ :=
  let d := across (direction i)
  let t := p.time d
  caps (p.tubes d) (p.jobs d) (p.E ^ (1 / 8 : ℝ)) (p.E ^ (-5 / 6 : ℝ))
    (p.E ^ (-1 / 2 : ℝ)) ((p.E ^ (-1 / 3 : ℝ)) ^ 2) (first t (far i)) (last p.k t (far i))

theorem level_data :
    Measurable (p.level i) ∧ Integrable (p.level i) ∧ ∀ x, 0 ≤ p.level i x := by
  have pe := p.positive
  let d := across (direction i)
  exact cap_data (p.tubes d) (p.jobs d) (fun a => ((p.grid d).tube a).scaled.toBasic)
    (by positivity) (by positivity) _ _ _ _

theorem level_charge (angle : p.E ^ (-1 / 12 : ℝ) ≤ Real.pi / 8) :
    let d := (p.E ^ (-1 / 3 : ℝ)) ^ 2
    let D := (diskArea 200).toReal
    ENNReal.ofReal (2 * d) * (∫⁻ x, ENNReal.ofReal (p.level i x)) ≤
      p.midCost i * ENNReal.ofReal p.E + ENNReal.ofReal (step p.r * p.E) +
        2 * ENNReal.ofReal (2 * step p.r * (D * p.P.waste)) := by
  intro d D
  let axis := across (direction i)
  let ν := p.E ^ (-5 / 6 : ℝ)
  let μ := p.E ^ (-1 / 2 : ℝ)
  let W := p.E ^ (1 / 8 : ℝ)
  let t := p.time axis
  have pe := p.positive
  have pos : 0 < d := by unfold d; positivity
  have pw : 0 < W := by unfold W; positivity
  have pl : 0 ≤ (p.k : ℝ) := Nat.cast_nonneg _
  have nv : 0 ≤ ν := by unfold ν; positivity
  have basic (a) := ((p.grid axis).tube a).scaled.toBasic
  have zero (a) := ((p.grid axis).tube a).slope
  have outer {t : ℝ} := section_zero (p.jobs axis) pl (by positivity) angle basic zero nv (t := t)
  have floor := WallPeaks.floor_bound (p.grid axis) pl pw p.weight.narrow (step_pos p.r).le
  have endpoints :
      sectionCost (p.tubes axis) (p.jobs axis) W ν μ (first t (far i)) +
        sectionCost (p.tubes axis) (p.jobs axis) W ν μ (last p.k t (far i)) ≤
        ENNReal.ofReal (step p.r * p.E) := by
    cases far i
    · simp only [first, last, Bool.false_eq_true, ↓reduceIte,
        outer (t := -5) (.inl (by norm_num)) W μ, zero_add]
      exact (p.cut axis).charge
    · simp only [first, last, ↓reduceIte, outer (t := p.k + 5) (.inr (by linarith)) W μ, add_zero]
      exact (p.cut axis).charge
  rw [p.mid_eq i, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr pe).ne'
    ENNReal.ofReal_ne_top]
  refine (cap_integral _ (p.jobs axis) basic pw pos ν μ (first t (far i))
    (last p.k t (far i))).trans ?_
  rw [add_assoc (middle _ _ _ _ _ _ _)]
  exact add_le_add (add_le_add le_rfl endpoints) (mul_le_mul_right floor _)

end Board

private theorem convert_charge {v a : ℝ≥0∞} {E d x B t ε : ℝ}
    (pe : 0 < E) (pd : 0 < d) (nt : 0 ≤ t) (ne : 0 ≤ ε) (small : ε ≤ t)
    (nw : 0 ≤ x) (sw : x ≤ E) (pa : a ≤ ENNReal.ofReal (B - t - 4 * t * (diskArea 200).toReal))
    (margin : 0 < B - t - 4 * t * (diskArea 200).toReal)
    (cost : ENNReal.ofReal (2 * d) * v ≤ a * ENNReal.ofReal E + ENNReal.ofReal (ε * E) +
      2 * ENNReal.ofReal (2 * ε * ((diskArea 200).toReal * x))) :
    v ≤ ENNReal.ofReal (E / d * (B / 2)) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * d)).ne'
    ENNReal.ofReal_ne_top).mp
  refine cost.trans ((add_le_add (add_le_add (mul_le_mul_left pa _) le_rfl) le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul margin.le, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (B - t - 4 * t * (diskArea 200).toReal) * E + t * E +
      2 * (2 * t * ((diskArea 200).toReal * E)) := by gcongr
    _ = _ := by field_simp; ring

variable {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

/-- The entire cap integral is charged once, also when the limiting
middle cost is zero. B can be arbitrarily close to that limit. -/
theorem Limits.cap (f : Limits p i l b h) (pc : 0 < c) {B : ℝ} (hb : b.toReal < B) :
    ∀ᶠ n in atTop,
      let q := p n
      let X := q.E / (q.E ^ (-1 / 3 : ℝ)) ^ 2
      ∫ x in Ioc (0 : ℝ) q.k, q.level i x ≤ X * (B / 2) := by
  let D := (diskArea 200).toReal
  let t := (B - b.toReal) / (2 * (1 + 4 * D))
  have nd : 0 ≤ D := ENNReal.toReal_nonneg
  have pt : 0 < t := div_pos (sub_pos.mpr hb) (by positivity)
  have slack : b.toReal < B - t - 4 * t * D := by
    have eq : t * (2 * (1 + 4 * D)) = B - b.toReal :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [f.angle pc, f.small pt, limit_upper f.mid f.finiteMid slack]
    with n angle small mid
  intro q X
  have pe := q.positive
  have pl : 0 ≤ (q.k : ℝ) := Nat.cast_nonneg _
  have pb := ENNReal.toReal_nonneg.trans_lt hb
  obtain ⟨_, integ, nn⟩ := q.level_data i
  apply (ENNReal.ofReal_le_ofReal_iff (by unfold X; positivity : 0 ≤ X * (B / 2))).mp
  rw [ofReal_integral_eq_lintegral_ofReal integ.integrableOn (ae_of_all _ nn)]
  exact (setLIntegral_le_lintegral _ _).trans
    (convert_charge pe (by positivity) pt.le (step_pos q.r).le small
      (q.P.waste_nonneg pl pl) q.waste mid (ENNReal.toReal_nonneg.trans_lt slack)
      (q.level_charge i angle))

end SquarePacking.Deficiency.WallSequence
