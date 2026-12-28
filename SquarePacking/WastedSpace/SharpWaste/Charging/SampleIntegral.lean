module

public import SquarePacking.WastedSpace.SharpWaste.Charging.CenterPhase
public import SquarePacking.WastedSpace.SharpWaste.WindowResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint samples of a material section

Integrate over a half-unit interval centered on each selected
tile. The open tile interiors guarantee that those intervals
are disjoint, including their endpoints.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι α : Type*} {tile : ι → UnitSquare}

structure SampleRow (q : α → UnitSquare) (S : Finset α) (a b t : ℝ) : Prop where
  room : ∀ i ∈ S, (q i).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4)
  close : ∀ i ∈ S, |(q i).center.2 - t| ≤ 1 / 16
  angle : ∀ i ∈ S, |(q i).angle| ≤ 1 / 640

variable {d : TransportDirection} {S : Finset α} {I : α → ι} {a b t : ℝ}

theorem sample_integral
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (once : Set.InjOn I S)
    (row : SampleRow (d.sectionTile ∘ tile ∘ I) S a b t)
    {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ) :
    let q := d.sectionTile ∘ tile ∘ I
    (∑ i ∈ S, ‖gridPhase (ordinate s (q i)) - c‖) ≤
      2 * (∫ x in Icc a b, sectionError (phaseSection tile d t) c s x) +
      ∑ i ∈ S, 2 * Real.pi * (|(q i).angle| + |s| / 4) := by
  intro q
  let f := sectionError (phaseSection tile d t) c s
  let J := fun i => sample (q i)
  have sub (i) (hi : i ∈ S) : J i ⊆ Icc a b := by
    have w : (q i).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4) := row.room i hi
    exact Icc_subset_Icc (by linarith [w.1]) (by linarith [w.2])
  have inside (i) (hi : i ∈ S) (x) (hx : x ∈ J i) : (x, t) ∈ (q i).openTile :=
    sample_inside (row.angle i hi) (row.close i hi) hx
  have apart : (S : Set α).PairwiseDisjoint J := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun x h k =>
      disjoint_left.mp (sections_disjoint hd d (show I i ≠ I j from fun eq =>
        ne (once hi hj eq))) (inside i hi x h) (inside j hj x k)
  have fi : IntegrableOn f (Icc a b) :=
    integrableOn_sectionError (measurable_phaseSection hd d t) (norm_phaseSection tile d t)
      hc s measure_Icc_lt_top.ne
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
    have eq : phaseSection tile d t x = (q i).verticalPhase (x, t) :=
      axialPhase_interior (sections_disjoint hd d) (i := I i) mem
    unfold f sectionError
    rw [eq]
    exact sub_le_iff_le_add.mpr (sample_phase hx mem s c)
  have h := setIntegral_mono_on (μ := volume)
    (integrableOn_const (C := v) measure_Icc_lt_top.ne)
    (fi.mono_set (sub i hi)) measurableSet_Icc bound
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul] at h
  unfold v at h
  unfold J sample
  linarith only [h]

end SquarePacking.WastedSpace.SharpWaste.Charging
