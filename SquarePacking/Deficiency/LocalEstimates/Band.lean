module

public import SquarePacking.Deficiency.LocalEstimates.Columns
public import SquarePacking.Deficiency.LocalEstimates.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite strip concentration for the smoothed middle band

The two directional exclusions are charged independently. Outside both
sets of strips and all three exceptions, a point of the band would have
two flat phases. The signed column estimate forbids this.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

/-- For fixed α the number of strips per axis is at most C/κ and the area
missed is at most C κ R X. The same strips work for every admissible K.
In the deficiency regime e tends to zero and E e tends to infinity. -/
theorem middle_band {α : ℝ} (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ κ : ℝ}, P.waste ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * (α * e) →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle → C * e ≤ κ → κ ≤ 1 → 1 ≤ κ * (E * e) →
    let d := e ^ 2
    let R := E / e
    let X := E / d
    ∃ (V H : Finset ℤ) (S : Set Point),
      (V.card : ℝ) * κ ≤ C ∧ (H.card : ℝ) * κ ≤ C ∧ MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (C * κ * R * X) ∧
      ∀ z ∈ rect L L, z ∉ S → ∀ {K : ℝ}, (K + α) * d ≤ δ / 2 → (K + α) ^ 2 * d ≤ α →
        ‖capField P.pinwheelCompletion δ z‖ ∈ Icc (3 * α * d) (K * d) →
        z.1 ∈ cells R V ∨ z.2 ∈ cells R H := by
  obtain ⟨A, ha, loss⟩ := directional_loss (M := 10) (by norm_num) pa sa
  obtain ⟨B, hb, traces⟩ := column_traces (M := 10) le_rfl pa sa
  refine ⟨2 * A + B, by positivity, ?_⟩
  intro n L P hl E e δ κ he pe se large cut hs small sk room d R X
  have pd : 0 < d := sq_pos_of_pos pe
  have ne := (P.waste_nonneg hl hl).trans he
  have hp : 0 < δ := by linarith
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have le : A ≤ 2 * A + B := by linarith
  have ok := (mul_le_mul_of_nonneg_right le pe.le).trans small
  have pk := (mul_pos ha pe).trans_le ok
  have nr : 0 ≤ R := div_nonneg ne pe.le
  have nx : 0 ≤ X := div_nonneg ne pd.le
  obtain ⟨V, U, nv, mu, vu, vertical⟩ := loss P hl he pe se large cut hs ok sk .vertical
  obtain ⟨H, W, nh, mw, vw, horizontal⟩ := loss P hl he pe se large cut hs ok sk .horizontal
  obtain ⟨Z, mz, vz, model⟩ := traces P hl pd (pow_le_one₀ pe.le se) hp cap
  have flip : MeasurePreserving Prod.swap (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  refine ⟨V, H, U ∪ (Prod.swap ⁻¹' W) ∪ Z, nv.trans le, nh.trans le,
    (mu.union (flip.measurable mw)).union mz, ?_, ?_⟩
  · have price : B * P.waste / d ^ 2 ≤ B * κ * R * X := by
      calc
        _ ≤ B * E / d ^ 2 * (κ * (E * e)) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hb.le) (sq_nonneg _)).trans
            (le_mul_of_one_le_right (by positivity) room)
        _ = _ := by unfold R X d; field_simp
    apply (measure_union_le ..).trans
    apply (add_le_add (measure_union_le ..) vz).trans
    rw [flip.measure_preimage mw.nullMeasurableSet]
    apply (add_le_add (add_le_add vu vw) (ENNReal.ofReal_le_ofReal price)).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold R X d
    ring
  intro z hz out K big tiny band
  by_contra! miss
  have v := vertical z hz miss.1 (fun h => out (Or.inl (Or.inl h))) band.1
  have h := horizontal z.swap ⟨hz.2, hz.1⟩ miss.2 (fun h => out (Or.inl (Or.inr h))) band.1
  exact (model z hz (fun m => out (Or.inr m)) v big tiny band).1 h

end SquarePacking.Deficiency.LocalEstimates
