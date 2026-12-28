module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PartnerError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flat phases on the actual paths

Apply the retained-window theorem to the singleton entering label.
A fresh choice of origin for the same flow pads the two ends by as
much as the requested flatness test needs.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

theorem cross_flat {n : ℕ} {L e M α : ℝ} {P : Packing (Fin n) L L} {d : TransportDirection}
    {z : Point} (hl : 0 ≤ L)
    (flat : phaseFlat P.pinwheelCompletion d M e α (d.physical z)) :
    transverseFlat P (across d) M e α z.swap := by
  cases d with
  | horizontal => exact flat
  | vertical =>
    obtain ⟨c,h⟩ := flat
    change horizontalFlat (Quarter.packing P).pinwheelCompletion M e α (boardTurn L z)
    refine ⟨c,?_⟩
    rw [← (boardTurn_volume L).setIntegral_preimage_emb (boardTurn L).measurableEmbedding,
      Quarter.box_turn]
    simp_rw [Quarter.turned_cross P hl]
    exact h

theorem path_flat_on {C M α : ℝ} (pc : 0 < C) (pm : 0 < M) (pa : 0 < α) :
    ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (q : ℝ), 0 < q → 1 ≤ q * x ^ 9 →
    ∀ {n : ℕ} {δ : ℝ}
      {P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)}, P.waste ≤ C * q * x ^ 18 →
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
    ∀ {d : TransportDirection} {s : ℝ}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
      ∀ y ∈ Icc 0 (q * x ^ 30), ∃ U : Set ℝ, volume U ≤ ENNReal.ofReal (B * q * x ^ 23) ∧
      ∀ z ∈ Icc 0 (q * x ^ 30), z ∉ U → ∀ t ∈ Icc (-5) (q * x ^ 30 + 5),
        transverseFlat P (across d) M (1 / x ^ 6) α (t,move F y t z) := by
  obtain ⟨B,X,pb,_,get⟩ := retained_windows_on C M α pc pm pa
  refine ⟨B,pb,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (2 : ℝ)] with x big hi
  intro q pq enough n δ P waste lo cap d s F y hy
  have px : 0 < x := by linarith
  have cut : 1 / x ^ 4 ≤ δ / 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    nlinarith
  let R := 10 * M / (1 / x ^ 6)
  let l : ℝ := (⌊-R - 10⌋ : ℤ)
  let r := q * x ^ 30 + 10 + R
  have pl : l ≤ -R - 10 := Int.floor_le _
  have entry : gridPhase l = 1 := gridPhase_intCast _
  have pr : 0 < R := by unfold R; positivity
  have hy' : y ∈ Icc l r := ⟨by linarith [hy.1],by unfold r; linarith [hy.2]⟩
  obtain ⟨U,size,ok⟩ := get big pq enough P waste cut cap (by positivity : 0 < x ^ 2) le_rfl d
    (rebase F l) (by linarith) entry (by unfold r; positivity) _ hy'
  refine ⟨U,size,?_⟩
  intro z hz out t ht
  obtain ⟨a,eq,ret⟩ := ok _ hz out
  obtain ⟨b,bb,flat⟩ := (ret a a (left_mem_Icc.mpr le_rfl)
    (by rw [sub_self]; positivity)).2.2.2
  have e : b = a := le_antisymm bb.2 bb.1
  subst b
  have room : Icc (t - R) (t + R) ⊆ Icc l r :=
    Icc_subset_Icc (by linarith [ht.1]) (by unfold r; linarith [ht.2])
  have flat' := cross_flat (by positivity : 0 ≤ q * x ^ 30) (flat t room)
  have move_eq : move F y t z = (rebase F l).position t a := by
    rw [← eq,move]
    simp [rebase,F.label_position]
  rw [move_eq]
  exact flat'

theorem path_flat {C M α : ℝ} (pc : 0 < C) (pm : 0 < M) (pa : 0 < α) :
    ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {δ : ℝ}
      {P : Packing (Fin n) (x ^ 30) (x ^ 30)}, P.waste ≤ C * x ^ 18 →
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
    ∀ {d : TransportDirection} {s : ℝ}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
      ∀ y ∈ Icc 0 (x ^ 30), ∃ U : Set ℝ, volume U ≤ ENNReal.ofReal (B * x ^ 23) ∧
      ∀ z ∈ Icc 0 (x ^ 30), z ∉ U → ∀ t ∈ Icc (-5) (x ^ 30 + 5),
        transverseFlat P (across d) M (1 / x ^ 6) α (t,move F y t z) := by
  obtain ⟨B,pb,get⟩ := path_flat_on pc pm pa
  refine ⟨B,pb,?_⟩
  filter_upwards [get,eventually_ge_atTop (1 : ℝ)] with x flat hx
  have h := @flat 1 one_pos (by rw [one_mul]; exact one_le_pow₀ hx)
  rw [one_mul (x ^ 30)] at h
  simp only [mul_one] at h
  exact @h

end SquarePacking.WastedSpace.SharpWaste.Spans
