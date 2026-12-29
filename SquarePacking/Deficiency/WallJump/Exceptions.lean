module

public import SquarePacking.Deficiency.WallJump.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exceptional points at the high endpoint

Translate the W7 exceptions in the starting coordinates. Only
two strips of width five can lie outside the board in time. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallJump

open WastedSpace.SharpWaste

open Spans PhysicalWindows WallReturn

variable {ι : Type} {tile : ι → UnitSquare} {δ l r : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c H cap b rate p u : ℝ}
    {f g : Point → ℝ} {w : Point → ℝ≥0∞} {S : Set ℝ} {R : Set Point}

theorem exceptions {L : ℝ} (mr : MeasurableSet R) (ms : MeasurableSet S) (h : ℝ) :
    ∃ X : Set Point, MeasurableSet X ∧
      volume X ≤ volume R + ENNReal.ofReal 10 * volume S ∧
      ∀ z ∉ X, z.1 ∈ Icc (-5) (L + 5) → z.2 ∈ S →
        z.1 ∈ Icc 0 L ∧ (z.1,z.2+h) ∉ R := by
  let U := (fun z : Point => (z.1,z.2+h)) ⁻¹' R
  let J := Icc (-5 : ℝ) 0 ∪ Icc L (L + 5)
  have mu : MeasurableSet U := (measurable_fst.prodMk (measurable_snd.add_const h)) mr
  have eq : volume U = volume R := by
    rw [Measure.volume_eq_prod]
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_add_right volume h)).measure_preimage mr.nullMeasurableSet
  have mj : MeasurableSet J := measurableSet_Icc.union measurableSet_Icc
  have cost : volume J ≤ ENNReal.ofReal 10 := by
    apply (measure_union_le _ _).trans
    rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨U ∪ J ×ˢ S,mu.union (mj.prod ms),?_,?_⟩
  · apply (measure_union_le ..).trans
    rw [eq,show volume (J ×ˢ S) = volume J * volume S by
      rw [Measure.volume_eq_prod,Measure.prod_prod]]
    exact add_le_add le_rfl (mul_le_mul_left cost _)
  intro z hz time keep
  have out : z.1 ∉ J := fun m => hz (.inr ⟨m,keep⟩)
  refine ⟨⟨le_of_not_ge (fun h => out (.inl ⟨time.1,h⟩)),
    le_of_not_ge (fun h => out (.inr ⟨h,time.2⟩))⟩,?_⟩
  intro m
  apply hz
  left
  exact m

/-- The Jacobian estimate is only used at the second height. -/
theorem pull {v : Point → ℝ} {G : TransverseFlow v l} {cost : ℝ → ℝ}
    (budget : EntryBudget tile δ d G r cost)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (ht : t ∈ Icc l r)
    (pu : 0 < u) (su : u ≤ 1 / 2) (ms : MeasurableSet S)
    (safe : ∀ z ∈ S, Safe G cost y p u (p * u) (z + h))
    {q : Point → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ z, q (flight G y (fun z => z + h) z) ∂pathMeasure (Icc y t) S) ≤
      ENNReal.ofReal (1 + 4 * u) * ∫⁻ z, q z := by
  have m := WallEndpoints.shift_marginal budget hv hy pu su
    (measurableSet_Icc.prod ms) h (fun z hz => ⟨Icc_subset_Icc hy.1 ht.2 hz.1,safe _ hz.2⟩)
  have result := lintegral_mono' m (le_refl q)
  rw [lintegral_map mq (flight_measurable hv (measurable_id'.add_const h)),
    lintegral_smul_measure] at result
  rw [pathMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact result

theorem integrate {L : ℝ} {X Y : Point → ℝ} {Q : Point → ℝ≥0∞}
    (mq : Measurable Q) (mx : Measurable X) (my : Measurable Y)
    (ms : MeasurableSet S) (mr : MeasurableSet R) (h : ℝ)
    (span : Icc y t ⊆ Icc (-5) (L + 5))
    (top : ∀ z ∈ S, ∀ x ∈ Icc y t, X (x, z) ∈ Icc 0 H ∧ Y (x, z) ∈ Icc 0 H)
    (step : ∀ z : Point, z.1 ∈ Icc y t → z.2 ∈ S → z.1 ∈ Icc 0 L → (z.1,z.2+h) ∉ R →
      ENNReal.ofReal (jumpPart b (X z) (Y z)) ≤ Q z + ENNReal.ofReal rate *
        ENNReal.ofReal |Y z - X z|) :
    pairMass (Icc y t) S X Y (jumpPart b) ≤
      (∫⁻ z, Q z ∂pathMeasure (Icc y t) S) +
        (ENNReal.ofReal rate * pairMass (Icc y t) S X Y Spans.difference +
          ENNReal.ofReal H * (volume R + ENNReal.ofReal 10 * volume S)) := by
  obtain ⟨U,mu,cost,out⟩ := exceptions (L := L) mr ms h
  let ν := pathMeasure (Icc y t) S
  let extra := U.indicator fun _ => ENNReal.ofReal H
  have price : (∫⁻ z, extra z ∂ν) ≤ ENNReal.ofReal H *
      (volume R + ENNReal.ofReal 10 * volume S) := by
    unfold extra ν
    rw [lintegral_indicator mu,setLIntegral_const,pathMeasure,Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    exact mul_le_mul_right ((Measure.restrict_le_self U).trans cost) _
  have md : Measurable (fun z => ENNReal.ofReal rate * ENNReal.ofReal |Y z - X z|) :=
    measurable_const.mul (continuous_abs.measurable.comp (my.sub mx)).ennreal_ofReal
  apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl price))
  unfold pairMass Spans.difference
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left md,← lintegral_add_left mq]
  apply lintegral_mono_ae
  filter_upwards [path_mem (I := Icc y t) measurableSet_Icc ms] with z hz
  by_cases mem : z ∈ U
  · have bd : jumpPart b (X z) (Y z) ≤ H := by
      obtain ⟨⟨x₁,x₂⟩,y₁,y₂⟩ := top z.2 hz.2 z.1 hz.1
      change 0 ≤ X z at x₁
      change X z ≤ H at x₂
      change 0 ≤ Y z at y₁
      change Y z ≤ H at y₂
      unfold jumpPart
      split
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
      exact x₁.trans x₂
    rw [show extra z = ENNReal.ofReal H from indicator_of_mem mem _]
    exact (ENNReal.ofReal_le_ofReal bd).trans (le_add_self.trans le_add_self)
  obtain ⟨time,good⟩ := out z mem (span hz.1) hz.2
  exact (step _ hz.1 hz.2 time good).trans (add_le_add le_rfl le_self_add)

end SquarePacking.Deficiency.WallJump
