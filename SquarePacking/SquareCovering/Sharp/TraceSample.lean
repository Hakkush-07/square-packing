module

public import SquarePacking.SquareCovering.Sharp.ChordBudget
public import SquarePacking.SquareCovering.Sharp.SharedSlope
public import SquarePacking.WastedSpace.SharpWaste.Charging.UpperLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sampling the full phase on a private upper row -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {tiles : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z A B D M R : ℝ}
    {d : TransportDirection} {H w : ℝ → ℝ} {α : Type*} {S : Finset α} {I : α → BoardIndex n}
    {X : α → ℝ}
variable {t o : ℝ}

private theorem trace_sample (P : PricedRow tiles L d I S X o D t B l r u ρ A H)
    (cover : Covers tiles (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (row : SampleRow (d.sectionTile ∘ (complete tiles L) ∘ I) S a b t)
    {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ) :
    let q := d.sectionTile ∘ (complete tiles L) ∘ I
    (∑ i ∈ S, ‖gridPhase (ordinate s (q i)) - c‖) ≤
      2 * (∫ x in Icc a b, sectionError (tracePhase tiles L d t) c s x) +
      ∑ i ∈ S, 2 * Real.pi * (|(q i).angle| + |s| / 4) := by
  intro q
  let f := sectionError (tracePhase tiles L d t) c s
  let J := fun i => WastedSpace.SharpWaste.Charging.sample (q i)
  have sub (i) (hi : i ∈ S) : J i ⊆ Icc a b := by
    have w : (q i).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4) := row.room i hi
    exact Icc_subset_Icc (by linarith [w.1]) (by linarith [w.2])
  have inside (i) (hi : i ∈ S) (x) (hx : x ∈ J i) : (x, t) ∈ (q i).openTile :=
    sample_inside (row.angle i hi) (row.close i hi) hx
  have unique (i) (hi : i ∈ S) (x) (hx : x ∈ J i) :
      ∀ j, d.physical (x,t) ∈ ((complete tiles L) j).closedTile → j = I i := by
    apply P.price.private_point (P.position i hi) (P.height i hi)
    · rw [← transverse_center]
      change |x - (q i).center.1| ≤ _
      exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    rw [abs_sub_comm]
    exact (P.close i hi).trans (by norm_num)
  have hit (i) (hi : i ∈ S) (x) (hx : x ∈ J i) :
      d.physical (x,t) ∈ (complete tiles L (I i)).closedTile := by
    have m := (q i).openTile_subset_closedTile (inside i hi x hx)
    simpa only [q, Function.comp_apply, TransportDirection.closedTile_sectionTile,
      mem_preimage] using m
  have apart : (S : Set α).PairwiseDisjoint J := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun x h k => ne (P.once hi hj
      (unique j hj x k _ (hit i hi x h)))
  have fi : IntegrableOn f (Icc a b) :=
    integrableOn_sectionError_bounded (trace_measurable tiles L d t)
      (trace_norm cover hl opt d t) hc s measure_Icc_lt_top.ne
  have mass : (∑ i ∈ S, ∫ x in J i, f x) ≤ ∫ x in Icc a b, f x := by
    rw [← integral_biUnion_finset S (s := J) (fun _ _ => measurableSet_Icc) apart
      (fun i hi => fi.mono_set (sub i hi))]
    exact setIntegral_mono_set fi (ae_of_all _ fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall (iUnion₂_subset sub))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let v := ‖gridPhase (ordinate s (q i)) - c‖ - 2 * Real.pi * (|(q i).angle| + |s| / 4)
  have bound (x) (hx : x ∈ J i) : v ≤ f x := by
    have mem := inside i hi x hx
    have eq : tracePhase tiles L d t x = (q i).verticalPhase (x, t) := by
      classical
      have mems (j) : j ∈ ({I i} : Finset _) ↔
          d.physical (x,t) ∈ (complete tiles L j).closedTile := by
        rw [Finset.mem_singleton]
        exact ⟨fun eq => eq.symm ▸ hit i hi x hx, unique i hi x hx j⟩
      rw [tracePhase, phase_sum _ mems, Finset.sum_singleton, Rigidity.Current.jump]
      change gridPhase t + ((q i).verticalPhase (x,t) - gridPhase t) = _
      abel
    unfold f sectionError
    rw [eq]
    exact sub_le_iff_le_add.mpr (sample_phase hx mem s c)
  have h := setIntegral_mono_on (μ := volume)
    (integrableOn_const (C := v) measure_Icc_lt_top.ne)
    (fi.mono_set (sub i hi)) measurableSet_Icc bound
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul] at h
  unfold v at h
  unfold J WastedSpace.SharpWaste.Charging.sample
  linarith only [h]

theorem cover_lift (P : PricedRow tiles L d I S X o D t B l r u ρ A H)
    (cover : Covers tiles (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (row : SampleRow (d.sectionTile ∘ (complete tiles L) ∘ I) S a b t)
    (small : (b - a) * |s| ≤ 1 / 8) {c : ℂ} (hc : ‖c‖ = 1) :
    let q := d.sectionTile ∘ (complete tiles L) ∘ I
    ∃ z : ℝ, (∑ i ∈ S, |Interface.residual z s (q i)|) ≤
      (∫ x in Icc a b, sectionError (tracePhase tiles L d t) c s x) +
      ∑ i ∈ S, (Real.pi * (|(q i).angle| + |s| / 4) + 2 * |(q i).angle|) := by
  intro q
  have span (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      |ordinate s (q i) - ordinate s (q j)| ≤ 1 / 4 := by
    have xi : (q i).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4) := row.room i hi
    have xj : (q j).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4) := row.room j hj
    have xx : |((q i).center.1 - (q j).center.1) * s| ≤ 1 / 8 := by
      rw [abs_mul]
      apply le_trans _ small
      exact mul_le_mul_of_nonneg_right (abs_le.mpr
        ⟨by linarith [xi.1, xj.2], by linarith [xj.1, xi.2]⟩) (abs_nonneg _)
    have yi : |(q i).center.2 - t| ≤ 1 / 16 := row.close i hi
    have yj : |(q j).center.2 - t| ≤ 1 / 16 := row.close j hj
    unfold ordinate
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp yi, abs_le.mp yj, abs_le.mp xx])
  obtain ⟨z, bound⟩ := common_lift S (fun i => ordinate s (q i)) c span
  have cost := bound.trans (trace_sample P cover hl opt row hc s)
  have center (i) (hi : i ∈ S) :
      |Interface.residual z s (q i)| ≤ |ordinate s (q i) - z| + 2 * |(q i).angle| := by
    have h := face_error (η := 1 / 10) le_rfl (q := q i)
      (by linarith [show |(q i).angle| ≤ 1 / 640 from row.angle i hi])
      (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2)
      (by simp : |(q i).center.1 - (q i).center.1| ≤ 1 / 2)
    unfold Interface.residual ordinate
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp h, abs_le.mp (le_refl
      |(q i).center.2 - 1 / 2 - (q i).center.1 * s - z|)]
  refine ⟨z, (Finset.sum_le_sum center).trans ?_⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at cost ⊢
  linarith only [cost]

end SquarePacking.SquareCovering.Sharp
