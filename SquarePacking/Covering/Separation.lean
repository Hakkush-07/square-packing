module

public import SquarePacking.Covering.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-! # Duality on a finite set of tests

A point contributes one of finitely many membership vectors, even when it lies
on several tile boundaries. Separating their scaled convex hull from the vectors
above one gives the fractional packing alternative.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace SquarePacking.Covering

variable {ι : Type} [Fintype ι] (q : ι → UnitSquare) {B : ℝ}

private def pattern (B : ℝ) (p : Point) (i : ι) :=
  (q i).closedTile.indicator (fun _ => B) p

omit [Fintype ι] in
private theorem finite_patterns [Finite ι] (B : ℝ) : (range (pattern q B)).Finite := by
  apply (Set.Finite.pi' (fun _ : ι => (Set.finite_singleton B).insert 0)).subset
  rintro _ ⟨p, rfl⟩ i
  by_cases h : p ∈ (q i).closedTile <;> simp [pattern, h]

omit [Fintype ι] in
private theorem realize (hB : 0 ≤ B) {x : ι → ℝ}
    (hx : x ∈ convexHull ℝ (range (pattern q B))) :
    ∃ μ : Measure Point, IsFiniteMeasure μ ∧ μ.real univ = B ∧
      ∀ i, μ.real (q i).closedTile = x i := by
  let T := {v : ι → ℝ | ∃ μ : Measure Point, IsFiniteMeasure μ ∧ μ.real univ = B ∧
      ∀ i, μ.real (q i).closedTile = v i}
  have sub : range (pattern q B) ⊆ T := by
    rintro _ ⟨p, rfl⟩
    refine ⟨B.toNNReal • Measure.dirac p, inferInstance, ?_, ?_⟩
    · rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hB]; simp [measureReal_def]
    · intro i
      rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hB, measureReal_def,
        Measure.dirac_apply' _ (q i).isClosed_closedTile.measurableSet]
      by_cases h : p ∈ (q i).closedTile <;> simp [pattern, h]
  have conv : Convex ℝ T := by
    rintro v ⟨μ, hμ, eqμ, hv⟩ w ⟨ν, hν, eqν, hw⟩ a b ha hb hab
    refine ⟨a.toNNReal • μ + b.toNNReal • ν, inferInstance, ?_, ?_⟩
    · rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
        Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, eqμ, eqν, ← add_mul, hab, one_mul]
    · intro i
      rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
        Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, hv, hw]
      rfl
  exact convexHull_min sub conv hx

private theorem coefficients (f : (ι → ℝ) →L[ℝ] ℝ) {v : ℝ}
    (hv : ∀ x ∈ Ici (1 : ι → ℝ), v < f x) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x, f x = ∑ i, x i * w i := by
  classical
  let e (i : ι) : ι → ℝ := Pi.single i 1
  refine ⟨fun i => f (e i), ?_, fun x => ?_⟩
  · intro i
    by_contra! hi
    let a := (v - f 1) / f (e i)
    have ha : 0 ≤ a := div_nonneg_of_nonpos (sub_nonpos.mpr (hv 1 self_mem_Ici).le) hi.le
    have he : 0 ≤ e i := Pi.single_nonneg.mpr zero_le_one
    have lt := hv (1 + a • e i) (le_add_of_nonneg_right (smul_nonneg ha he))
    rw [map_add, map_smul, smul_eq_mul, show a * f (e i) = v - f 1 from
      div_mul_cancel₀ _ hi.ne] at lt
    linarith
  · have dec : ∑ i, x i • e i = x := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    simpa using congrArg f dec.symm

/-- If all fractional packings on a finite family have weight at most the positive
budget B, a single measure of that mass covers the family. -/
theorem finite_cover (hB : 0 < B) (outside : ∃ p, ∀ i, p ∉ (q i).closedTile)
    (bound : ∀ a, Fractional q a → ∑ i, a i ≤ B) :
    ∃ μ : Measure Point, IsFiniteMeasure μ ∧ μ.real univ = B ∧
      ∀ i, 1 ≤ μ.real (q i).closedTile := by
  let K := convexHull ℝ (range (pattern q B))
  by_cases disj : Disjoint K (Ici 1)
  · obtain ⟨f, u, v, hK, huv, hv⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((finite_patterns q B).isCompact_convexHull ℝ)
      (convex_Ici _) isClosed_Ici disj
    obtain ⟨w, hw, rep⟩ := coefficients f hv
    have hp (p) := hK _ (subset_convexHull ℝ _ (mem_range_self (f := pattern q B) p))
    obtain ⟨z, hz⟩ := outside
    have hu : 0 < u := by
      have e : pattern q B z = 0 := funext fun i => indicator_of_notMem (hz i) _
      simpa only [e, map_zero] using hp z
    have weight := bound (fun i => B * w i / u) ⟨fun i => by have := hw i; positivity, by
      intro x
      have hx := hp x
      rw [rep] at hx
      calc
        _ = (∑ i, pattern q B x i * w i) / u := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : x ∈ (q i).closedTile <;> simp [pattern, h]
        _ ≤ 1 := (div_le_one hu).mpr hx.le⟩
    have big := huv.trans (hv 1 self_mem_Ici)
    simp only [rep, Pi.one_apply, one_mul] at big
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hu] at weight
    exact False.elim ((mul_lt_mul_of_pos_left big hB).not_ge weight)
  · obtain ⟨x, hx, le⟩ := not_disjoint_iff.mp disj
    obtain ⟨μ, fin, total, eq⟩ := realize q hB.le hx
    exact ⟨μ, fin, total, fun i => (le i).trans_eq (eq i).symm⟩

end SquarePacking.Covering
