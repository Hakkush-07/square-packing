module

public import SquarePacking.WastedSpace.SharpWaste.PackingRows
public import SquarePacking.WastedSpace.SharpWaste.RowPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From slab costs to a comparison with arbitrary marginals

The transport data may depend on the pair, with a cost majorized by
an integrable function at the first point. The coefficient of discarded
area is independent of the comparison radius and slab parameters.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Quantitative form of the pair reduction. The remaining transport input
is a good half-interval in each slab outside U and a bound on the integral of R.
No fixed shift or bound on the total mass of the pair measure is used. -/
theorem packing_pairs {M α T K : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (hk : 4 ≤ K) (kt : 32 * T ≤ K) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e δ : ℝ}, 0 < e → e ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 → (T + α) * e ≤ δ / 2 →
      let tile := P.pinwheelCompletion
      let g := fun z => ‖capField tile δ z‖
      let valid := fun z => g z ∈ Icc (3 * α * e) (T * e) ∧ horizontalFlat tile M e α z
      ∀ {μ : Measure (Point × Point)} {B : ℝ≥0∞}, μ.map Prod.fst ≤ B • volume →
        μ.map Prod.snd ≤ B • volume →
      ∀ {U : Set Point}, MeasurableSet U → ∀ {R : Point → ℝ}, Integrable R → (∀ z, 0 ≤ R z) →
      (∀ᵐ z ∂μ, valid z.1 ∧ valid z.2 ∧
        (z.1 ∉ U → z.2 ∉ U → RowTransport tile z.1 z.2 M e T (R z.1))) →
      (∫⁻ z, ENNReal.ofReal |g z.1 - g z.2| ∂μ) ≤
        2 * B * (ENNReal.ofReal ((1 + 12 * K) * (C * P.waste / e + ∫ z, R z)) +
          ENNReal.ofReal (T * e) * (ENNReal.ofReal (A * P.waste / e ^ 2) + volume U)) := by
  obtain ⟨A, C, hA, hC, rows⟩ := packing_rows hm ha ha'
  refine ⟨A, C, hA, hC, ?_⟩
  intro n L P hl e δ he he' hp hs room tile g valid μ B left right U mu R ir nr data
  obtain ⟨S, F, ms, size, ii, nn, total, tr⟩ := rows P hl he he'
  have nk : 0 ≤ K := by linarith
  have k : 0 ≤ 1 + 12 * K := by positivity
  let D := fun z => (1 + 12 * K) * (F z + R z)
  have ni (z) : 0 ≤ D z := mul_nonneg k (add_nonneg (nn _) (nr _))
  have top : (∫ z, D z) ≤ (1 + 12 * K) * (C * P.waste / e + ∫ z, R z) := by
    unfold D
    rw [integral_const_mul, integral_add ii ir]
    exact mul_le_mul_of_nonneg_left (add_le_add total le_rfl) k
  apply le_trans _ (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal top)
    (mul_le_mul_right ((measure_union_le S U).trans (add_le_add size le_rfl))
      (ENNReal.ofReal (T * e)))) (2 * B))
  apply two_marginals left right (ms.union mu) ((ii.add ir).const_mul _) ni
  filter_upwards [data] with z hz
  obtain ⟨⟨band, flat⟩, ⟨band', flat'⟩, good⟩ := hz
  refine ⟨abs_le.mpr ⟨by linarith [band'.2, show 0 ≤ g z.1 from norm_nonneg _],
    by linarith [band.2, show 0 ≤ g z.2 from norm_nonneg _]⟩, ?_⟩
  intro x y
  apply (row_pair (P.pinwheelCompletion_disjoint hl hl) (by linarith : 1 ≤ M) he hk kt
    (tr _ (fun h => x (Or.inl h)) flat hp hs room band)
    (tr _ (fun h => y (Or.inl h)) flat' hp hs room band')
    (good (fun h => x (Or.inr h)) (fun h => y (Or.inr h)))).trans
  simp only [Pi.add_apply]
  linarith only [mul_nonneg nk (nn z.1), nr z.1, nr z.2, mul_nonneg nk (nr z.1),
    mul_nonneg nk (nr z.2)]

end SquarePacking.WastedSpace.SharpWaste
