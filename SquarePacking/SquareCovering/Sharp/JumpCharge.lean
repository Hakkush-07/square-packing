module

public import SquarePacking.SquareCovering.Sharp.ReturnGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High and low partners charged at the original high point -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
variable {V : ℝ → ℝ → ℝ} {ξ g f : Point → ℝ≥0∞} {area price lines : ℝ≥0∞}
    {E α e τ β θ : ℝ} {χ : ℝ → ℝ}

def spanEdgeCost (a b K : ℝ) (z : Point) :=
  (endStrips a b).indicator (fun _ => 2 * ENNReal.ofReal K) z.1

theorem ends_cost (a b K : ℝ) (S : Set ℝ) :
    (∫⁻ z, spanEdgeCost a b K z ∂pathMeasure (uIcc a b) S) ≤
      2 * ENNReal.ofReal K * ENNReal.ofReal 20 * volume S := by
  have m : Measurable (spanEdgeCost a b K) :=
    (measurable_const.indicator (end_strips a b).1).comp measurable_fst
  have h : (∫⁻ x in uIcc a b, (endStrips a b).indicator
      (fun _ => 2 * ENNReal.ofReal K) x) ≤ 2 * ENNReal.ofReal K * ENNReal.ofReal 20 := by
    apply (setLIntegral_le_lintegral _ _).trans
    rw [lintegral_indicator (end_strips a b).1, setLIntegral_const]
    exact mul_le_mul_right (end_strips a b).2 _
  rw [← iterated_eq m, ← setLIntegral_const]
  exact lintegral_mono fun _ => h

include data

theorem SpanSample.jump_point (j : Bool) (cost : (∫ y, D y) ≤ E) (room : p + 2 * E < J)
    (inside : ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
      move F a u z ∈ Icc 0 L)
    (flat : FlatOn F a p S 10 e α)
    (core : ∀ x ∈ uIcc a (ends j), x ∉ endStrips a (ends j) → x ∈ Icc 0 L ∧ χ x = 1)
    (field : FieldEstimate t L δ α e K τ V ξ area)
    (paid : Pays (fun z => ‖vector t L δ z‖) V χ (mask η (column t L δ a))
      (mask η (-column t L δ a)) B (-stepSize .vertical j p) ξ f)
    (cut : 3 * α * e ≤ 2 * β) (nb : 0 ≤ β) (nl : 0 ≤ θ) (slack : τ ≤ θ * β)
    {z : Point} (ht : z.1 ∈ uIcc a (ends j)) (hz : z.2 ∈ S) :
    let Y := partner (column t L δ a) j p
    let l := travel F a id z
    let h := travel F a Y z
    2 * ENNReal.ofReal (jumpPart β l h) ≤ f (flight F a Y z) +
      (2 * ENNReal.ofReal θ * ENNReal.ofReal |h - l| + spanEdgeCost a (ends j) K z) := by
  intro Y l h
  by_cases jump : l < β ∧ 2 * β ≤ h
  case neg => simp [jumpPart, jump]
  have gap : β ≤ h - l := by linarith only [jump.1, jump.2]
  rw [jumpPart, ite_eq_left jump, abs_of_nonneg (nb.trans gap)]
  have lo : 0 ≤ l := norm_nonneg _
  have tm := (data.out j).sub data.ha ht
  have hi : h ≤ K := (data.peak (data.launch j) hz tm).2
  by_cases bad : z.1 ∈ endStrips a (ends j)
  · unfold spanEdgeCost
    rw [indicator_of_mem bad]
    exact le_add_left (le_add_left (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal ((sub_le_self h lo).trans hi)) _))
  obtain ⟨board, on⟩ := core _ ht bad
  have step := (data.launch j).step _ hz
  have lim := field.lower (flight F a Y z) ⟨board, inside _ hz _ step _ tm⟩
    (flat _ hz _ step _ tm) ⟨cut.trans jump.2, hi⟩
  have k := paid z.1 (flight F a Y z).2 (flight F a id z).2 τ on
    (data.mask_step j cost room ht hz) lim
  have free : ENNReal.ofReal τ ≤ ENNReal.ofReal θ * ENNReal.ofReal (h - l) := by
    rw [← ENNReal.ofReal_mul nl]
    exact ENNReal.ofReal_le_ofReal (slack.trans (mul_le_mul_of_nonneg_left gap nl))
  rw [mul_assoc]
  exact k.trans (add_le_add le_rfl (le_add_right (mul_le_mul_right free _)))

def jumpPrice (H K θ p : ℝ) (price lines size : ℝ≥0∞) :=
  ENNReal.ofReal (1 + 4 * H) * price +
    (2 * ENNReal.ofReal θ * (ENNReal.ofReal (18 * p) * lines) +
      2 * ENNReal.ofReal K * ENNReal.ofReal 20 * size)

theorem SpanSample.jump_total (j : Bool) (cost : (∫ y, D y) ≤ E) (room : p + 2 * E < J)
    (inside : ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
      move F a u z ∈ Icc 0 L)
    (flat : FlatOn F a p S 10 e α)
    (core : ∀ x ∈ uIcc a (ends j), x ∉ endStrips a (ends j) → x ∈ Icc 0 L ∧ χ x = 1)
    (field : FieldEstimate t L δ α e K τ V ξ area)
    (paid : Pays (fun z => ‖vector t L δ z‖) V χ (mask η (column t L δ a))
      (mask η (-column t L δ a)) B (-stepSize .vertical j p) ξ f)
    (cut : 3 * α * e ≤ 2 * β) (nb : 0 ≤ β) (nl : 0 ≤ θ) (slack : τ ≤ θ * β)
    (mf : Measurable f) (pf : (∫⁻ z, f z) ≤ price)
    (mg : Measurable g) (ig : (∫⁻ z, g z) ≤ lines)
    (vert : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap)) :
    2 * spanPairs F S a p (ends j) j (jumpPart β) ≤ jumpPrice H K θ p price lines (volume S) := by
  let ν := pathMeasure (uIcc a (ends j)) S
  let v := partner (column t L δ a) j p
  let X := travel F a id
  let Y := travel F a v
  have ma : Measurable (fun z => f (flight F a v z)) :=
    mf.comp (flight_measurable data.cv (data.launch j).measurable)
  have mb : Measurable (fun z => 2 * ENNReal.ofReal θ * ENNReal.ofReal |Y z - X z|) :=
    measurable_const.mul (continuous_abs.measurable.comp ((data.angle (data.launch j)).sub
      (data.angle (launch_id data.line.measurable p)))).ennreal_ofReal
  have h : (∫⁻ z, 2 * ENNReal.ofReal (jumpPart β (X z) (Y z)) ∂ν) ≤
      ∫⁻ z, f (flight F a v z) +
        (2 * ENNReal.ofReal θ * ENNReal.ofReal |Y z - X z| + spanEdgeCost a (ends j) K z) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [path_mem (I := uIcc a (ends j)) measurableSet_uIcc
      data.line.measurable] with z hz
    exact data.jump_point j cost room inside flat core field paid cut nb nl slack hz.1 hz.2
  rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), lintegral_add_left ma,
    lintegral_add_left mb, lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ENNReal.ofReal_ne_top)] at h
  have sub := (data.out j).sub data.ha
  exact h.trans (add_le_add
    ((data.area (data.launch j) measurableSet_uIcc sub mf).trans (mul_le_mul_right pf _))
    (add_le_add (mul_le_mul_right ((data.difference_cost j measurableSet_uIcc sub mg vert).trans
      (mul_le_mul_right ig _)) _) (ends_cost ..)))

end SquarePacking.SquareCovering.Sharp
