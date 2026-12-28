module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartBand
import Mathlib.Tactic.Linarith

/-! # The restarted reading in the buffer of the chosen cut -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p b t y B a σ : ℝ}

private theorem reading_low {V : ℝ → ℝ → ℝ} {g : Point → ℝ} {z : Point}
    {u : ℝ} (sep : 2 * b < p) (lo : u ≤ b) :
    ENNReal.ofReal (reading V p b z) ≤ above V g z.2 z.1 + ENNReal.ofReal |g z - u| := by
  have pos := sub_pos.mpr sep
  by_cases small : V z.2 z.1 ≤ b
  · simp [reading,truncate_low sep small]
  have step : reading V p b z ≤ max 0 (V z.2 z.1 - b) := by
    apply (mul_le_mul_of_nonneg_left (min_le_right ..) pos.le).trans
    rw [mul_max_of_nonneg _ _ pos.le,mul_zero,mul_div_cancel₀ _ pos.ne']
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge small))] at step
  exact (ENNReal.ofReal_le_ofReal
    (show reading V p b z ≤ V z.2 z.1 - g z + |g z - u| by
      linarith [le_abs_self (g z - u)])).trans (ENNReal.ofReal_add_le ..)

def bufferMass (p b x σ W : ℝ) :=
  ENNReal.ofReal (x ^ 21) + ENNReal.ofReal (Classical.choose raw_total * W) +
    ENNReal.ofReal (p - 2 * b) * ENNReal.ofReal (σ * x ^ 36)

/-- The bound uses the area of high tiles in this buffer only. On the
rest of the buffer, the truncation removes the low inclination exactly.
The two comparison errors are paid once on the entire plane. -/
theorem SmallBuffer.reading_mass
    (small : SmallBuffer P x a σ B (across (axis j)) y)
    (ex : ExcessCap f R j) (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (nt : 0 ≤ t) (tb : t ≤ b) (sep : 2 * b < p)
    (single : SingleHigh P.pinwheelCompletion δ t p) (floor : √(2 * a) / 2 / x ^ 6 ≤ p) :
    (∫⁻ z in {z : Point | |z.2 - y| ≤ B * x ^ 12},
      ENNReal.ofReal (reading (rowSignal f R j) p b z)) ≤ bufferMass p b x σ P.waste := by
  obtain ⟨E,me,ce,above'⟩ := ex
  let tile := P.pinwheelCompletion
  let d := axis j
  have st : Typical.Separated tile δ 1 0 0 0 :=
    fun i => ⟨(single.2.2 i).elim (fun h => h.trans (single.2.1.trans single.1))
      (fun h => h.trans_le single.1),.inr (by simpa using (tile i).inclination_nonneg)⟩
  let e := fun z => ENNReal.ofReal |(|signedField tile δ z| - raw P.tile z)|
  have m : Measurable e := ((contDiff_signedField tile (P.pinwheelCompletion_disjoint hl hl)
    hp).continuous.abs.measurable.sub (measurable_tileField _ P.disjoint _)).norm.ennreal_ofReal
  let U := material P (√(2 * a) / 2 / x ^ 6) ∩
    {z | |transverse (across d) z - y| ≤ B * x ^ 12}
  let F := (toMeasurable volume U).indicator (fun _ => ENNReal.ofReal (p - 2 * b))
  have fee : (∫⁻ z, (E z + e (d.physical z)) + F (d.physical z)) ≤
      bufferMass p b x σ P.waste := by
    have ma : Measurable (fun z => E z + e (d.physical z)) :=
      me.add (m.comp d.physical.continuous.measurable)
    rw [lintegral_add_left ma,lintegral_add_left me,d.lintegral_physical,d.lintegral_physical,
      show (∫⁻ z, F z) = _ from lintegral_indicator (measurableSet_toMeasurable volume U) _,
      setLIntegral_const,measure_toMeasurable]
    exact add_le_add (add_le_add ce ((Classical.choose_spec raw_total).2 P hl hp hs st))
      (mul_le_mul_right small _)
  apply le_trans _ fee
  let T := {z : Point | |z.2 - y| ≤ B * x ^ 12}
  have mt : MeasurableSet T :=
    measurableSet_le (measurable_snd.sub measurable_const).norm measurable_const
  rw [← lintegral_indicator mt]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz]
    by_cases eq : raw P.tile (d.physical z) = p
    · obtain ⟨_,i,hi,tilt⟩ := high_mem (P := P) (d := d) (z := z)
        (by linarith : 0 < p) (by simp [high,highBit,eq])
      have mem : d.physical z ∈ U := by
        refine ⟨⟨i,floor.trans_eq tilt.symm,(P.tile i).openTile_subset_closedTile hi⟩,?_⟩
        change |transverse (across d) (d.physical z) - y| ≤ B * x ^ 12
        rwa [show transverse (across d) (d.physical z) = z.2 by cases j <;> rfl]
      apply le_add_left
      change _ ≤ F (d.physical z)
      unfold F
      rw [indicator_of_mem (subset_toMeasurable volume U mem)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (sub_pos.mpr sep).le (min_le_left ..))
    have low : raw P.tile (d.physical z) ≤ b := by
      unfold raw at *
      by_cases hit : ∃ i, d.physical z ∈ (P.tile i).openTile
      · obtain ⟨i,hi⟩ := hit
        rw [tileField_of_mem P.tile P.disjoint _ hi] at eq ⊢
        exact ((single.2.2 (.inl i)).resolve_right eq).trans tb
      rw [tileField_of_outside _ _ (not_exists.mp hit)]
      exact nt.trans tb
    apply le_add_right
    apply (reading_low (g := magnitude tile δ d) sep low).trans
    apply add_le_add (above' z)
    simp only [magnitude,st.norm hs,e,le_refl]
  rw [indicator_of_notMem hz]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Gap
