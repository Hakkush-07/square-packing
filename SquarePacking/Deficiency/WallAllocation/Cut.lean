module

public import SquarePacking.Deficiency.WallAllocation.Straight
public import SquarePacking.Deficiency.LocalEstimates.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single cut for both middle caps

Average over a band of times. Away from the lower threshold the
middle profile costs at most the field energy divided by the threshold
plus the straight comparison error. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Filter Spans Charging PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ W : ℝ} {I : Finset ℤ}
    {Q : ↥I → Tube tile δ} {R : ↥I → Work}
    {ν μ : ℝ} {g : Point → ℝ}

private theorem at_point (Q : Tube tile δ) (R : Work) (basic : Q.Basic) (pn : 0 < ν) (a t μ : ℝ) :
    ENNReal.ofReal (middleProfile Q R ν μ t) ≤
      ENNReal.ofReal (1 / ν) * ENNReal.ofReal (a ^ 2) + ENNReal.ofReal |a - uncut Q R t|
    := by
  have slope : a - ν ≤ 1 / ν * a ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ pn]
    nlinarith [sq_nonneg (a - ν)]
  have neg : uncut Q R t - Q.floor / Q.M ≤ uncut Q R t := by
    exact sub_le_self _ (div_nonneg basic.floor basic.weight.pos.le)
  have enough : middleProfile Q R ν μ t ≤ 1 / ν * a ^ 2 + |a - uncut Q R t| := by
    have pos : 0 ≤ 1 / ν * a ^ 2 + |a - uncut Q R t| := by positivity
    apply max_le _ pos
    apply sub_le_iff_le_add.mpr
    apply le_trans (min_le_left _ _)
    apply max_le _ (add_nonneg pos pn.le)
    exact neg.trans (by linarith only [slope, neg_le_abs (a - uncut Q R t)])
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal enough

private theorem cost_cell (Q : Tube tile δ) (R : Work) (basic : Q.Basic)
    (pn : 0 < ν) (cg : Continuous g) (x μ : ℝ) {J : Set ℝ} (inside : J ⊆ Icc R.first R.last) :
    (∫⁻ t in J, ENNReal.ofReal (middleProfile Q R ν μ t)) ≤
      ENNReal.ofReal (1 / ν) * (∫⁻ t, ENNReal.ofReal (g (x, t) ^ 2)) +
        pathLoss g Q R (fun _ => x) := by
  have m : Measurable (fun t => ENNReal.ofReal (g (x, t) ^ 2)) :=
    ((cg.comp (continuous_const.prodMk continuous_id)).pow 2).measurable.ennreal_ofReal
  apply (lintegral_mono fun t => at_point Q R basic pn (g (x, t)) t μ).trans
  rw [lintegral_add_left (m.const_mul _), lintegral_const_mul _ m]
  exact add_le_add (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
    (lintegral_mono_set inside)

theorem cut_average (basic : ∀ i, (Q i).Basic)
    (cp : ∀ i, Continuous (uncut (Q i) (R i))) (pw : 0 < W)
    (pn : 0 < ν) (cg : Continuous g) (μ : ℝ) {J : Set ℝ}
    (inside : ∀ i, J ⊆ Icc (R i).first (R i).last) :
    (∫⁻ t in J, sectionCost Q R W ν μ t) ≤
      ENNReal.ofReal (1 / ν) * (∫⁻ x, ∫⁻ t, ENNReal.ofReal (g (x, t) ^ 2)) +
        straightError W Q R g := by
  let energy := fun x : ℝ => ∫⁻ t, ENNReal.ofReal (g (x, t) ^ 2)
  have me : Measurable (fun x => ∫⁻ t, ENNReal.ofReal (g (x, t) ^ 2)) :=
    (show Measurable (fun z => ENNReal.ofReal (g z ^ 2)) from
      (cg.pow 2).measurable.ennreal_ofReal).lintegral_prod_right'
  have sep : (↑(Finset.univ : Finset ↥I) : Set ↥I).PairwiseDisjoint (fun i => labels W i) :=
    fun _ _ _ _ ne => labels_disjoint pw (fun e => ne (Subtype.ext e))
  have all : (∑ i : ↥I, ∫⁻ x in labels W i, energy x) ≤ ∫⁻ x, energy x := by
    rw [← lintegral_biUnion_finset sep (fun _ _ => measurableSet_Ioo)]
    exact setLIntegral_le_lintegral _ _
  have m (i : ↥I) : Measurable (fun t => ENNReal.ofReal W *
      ENNReal.ofReal (middleProfile (Q i) (R i) ν μ t)) := by
    have c : Continuous ((Q i).clipped (R i)) :=
      ((cp i).sub continuous_const).max continuous_const
    have profile := ((c.min (continuous_const (y := μ))).sub
      (continuous_const (y := ν))).max (continuous_const (y := 0))
    exact measurable_const.mul profile.measurable.ennreal_ofReal
  unfold sectionCost
  rw [lintegral_finsetSum _ (fun i _ => m i)]
  apply le_trans _ (add_le_add (mul_le_mul_right all (ENNReal.ofReal (1 / ν))) le_rfl)
  rw [Finset.mul_sum, straightError, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have per := lintegral_mono (μ := volume.restrict (labels W i))
    (fun x => cost_cell (Q i) (R i) (basic i) pn cg x μ (inside i))
  rw [setLIntegral_const, labels, Real.volume_Ioo, cell_width, mul_comm,
    lintegral_add_left (me.const_mul _), lintegral_const_mul _ me] at per
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact per

private theorem one_time {p : ℝ → ℝ≥0∞} {B E : ℝ} (a : ℝ) (pb : 0 < B) (pe : 0 < E)
    (cost : (∫⁻ t in Icc (a - E ^ 2) (a + E ^ 2), p t) ≤ ENNReal.ofReal (B * E ^ 2)) :
    ∃ t ∈ Icc (a - E ^ 2) (a + E ^ 2), p t ≤ ENNReal.ofReal B := by
  by_contra! fail
  have h : (∫⁻ _ in Icc (a - E ^ 2) (a + E ^ 2), ENNReal.ofReal B) ≤
      ENNReal.ofReal (B * E ^ 2) :=
    (setLIntegral_mono' measurableSet_Icc (fun t ht => (fail t ht).le)).trans cost
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul pb.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith only [h, mul_pos pb (sq_pos_of_pos pe)]

/-- With ν = E^(-5/6), the extra charge is O(E^(5/6)) before
normalizing by E. The same t works for both halves. -/
theorem choose_cut :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ K D : ℝ, ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let W := E ^ (1 / 8 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L l r : ℝ} {P : Packing (Fin n) L L}, 0 ≤ L → P.waste ≤ E →
    ∀ {dir : TransportDirection} {U Y e α ξ J A ρ b γ η : ℝ} {I : Finset ℤ}
      {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
      {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l},
      Grid F r W U Y e α β K J A ρ ξ D b γ I Q →
      γ ≤ 1 / 10 → profiles Q R l r K ρ η → ∀ ν > (0 : ℝ), ∀ μ a : ℝ,
      (∀ i, Icc (a - E ^ 2) (a + E ^ 2) ⊆ Icc (R i).first (R i).last) →
      ∃ t ∈ Icc (a - E ^ 2) (a + E ^ 2), sectionCost Q R W ν μ t ≤ ENNReal.ofReal (C / ν + B) := by
  obtain ⟨C, pc, energy⟩ := LocalEstimates.field_energy
  obtain ⟨T, V, pT, pv, cmp⟩ := WallProfiles.w17
  let A := (diskArea 200).toReal
  have na : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨C, 4 * T * A + V, pc, by positivity, fun K D => ?_⟩
  filter_upwards [WallEndpoints.label_scales zero_lt_one 1 1, cmp K D] with E scale bound
  intro δ W β n L l r P hl waste dir U Y e α ξ J A' ρ b γ η I Q R F grid sg data ν pn μ a span
  obtain ⟨one, hp, cut, _⟩ := scale
  have pe := zero_lt_one.trans_le one
  have pw : 0 < W := Real.rpow_pos_of_pos pe _
  have hs : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at cut
    unfold slopeCutoffAngle at cut
    linarith [Real.pi_pos]
  have cg : Continuous (magnitude P.pinwheelCompletion δ dir) := ((field_regular
    (P.pinwheelCompletion_disjoint hl hl) hp hs).1.comp dir.physical.continuous).norm
  have straight := (bound hl grid pw sg data).2
  have moment := (energy P hl hp hs waste one dir).2
  apply one_time a (by positivity) pe
  apply (cut_average (fun i => (grid.tube i).scaled.toBasic)
    (fun i => continuous_profile hl hp (data i).2.2) pw pn cg μ span).trans
  apply (add_le_add (mul_le_mul_right moment _) straight).trans
  have nn := P.waste_nonneg hl hl
  have rate : 2 * W + 2 ≤ 4 * E := by
    have le : W ≤ E := Real.rpow_le_self_of_one_le one (by norm_num)
    linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1 / ν * (C * E ^ 2) + (4 * E * T * (A * E) + V * E ^ 2) := by
      unfold A at *
      gcongr
    _ = _ := by ring

end SquarePacking.Deficiency.WallAllocation
