module

public import SquarePacking.SquareCovering.Sharp.SampleRows
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilt difference along two paths launched on the same sample -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans

/-- Observe any signed displacement up to 1/e² at a fixed column and
follow both trajectories to either end. The integral is over the times
and heights where both angles are in the specified band. The same set V
works for every signed displacement and both time intervals. -/
theorem sampled_pairs {α T ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (nt : 0 ≤ T) (pos : 0 < ε) :
    ∃ X ≥ (5 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      X ≤ x → 0 < δ → δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      ∀ᵐ s : ℝ, s ≤ -(x ^ 25 + 11) → ∀ r ≥ L + (x ^ 25 + 11),
      ∀ F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s,
      let E := transportFactor * (n - L ^ 2 : ℝ)
      let e := 1 / x ^ 24
      let g := fun z => ‖vector t L δ z‖
      ∀ a ∈ Icc 0 L, ∃ V : Set ℝ, MeasurableSet V ∧
        volume V ≤ ENNReal.ofReal (9 * E * x ^ 23 + 2 * (x ^ 26 + E)) ∧
        ∀ h : ℝ, |h| ≤ x ^ 48 → ∀ {G I : Set ℝ}, MeasurableSet G → MeasurableSet I →
        I ⊆ Icc (-10) (L + 10) →
        (∀ y ∈ G, y ∈ Icc 0 L \ V ∧ y + h ∈ Icc 0 L \ V) →
        let p := flight F a id
        let q := flight F a (fun y => y + h)
        let A := {z | g (p z) ∈ Icc (3 * α * e) (T * e) ∧ g (q z) ∈ Icc (3 * α * e) (T * e)}
        (∫⁻ z in A, ENNReal.ofReal |g (q z) - g (p z)| ∂pathMeasure I G) ≤
          ENNReal.ofReal (ε * (n - L ^ 2 : ℝ) / e ^ 2) := by
  obtain ⟨H, M, e₀, _, hm, p₀, pairs⟩ := covering_pairs ha ha' nt
    (by norm_num : (1 : ℝ) ≤ 3) (by positivity : 0 < ε / 4)
  obtain ⟨X, big, rows⟩ := regular_rows hm ha
  refine ⟨max X (max (1 / e₀) H), big.trans (le_max_left ..), ?_⟩
  intro n t L x δ c hl opt large hp hd small
  obtain ⟨hx, more⟩ := max_le_iff.mp large
  obtain ⟨bound, cap⟩ := max_le_iff.mp more
  have ox : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have hs' : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have mg : Measurable (fun z => ‖vector t L δ z‖) :=
    (vector_continuous t L hp hs').norm.measurable
  obtain ⟨K, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs' .horizontal).1
  filter_upwards [rows c hl opt hx hp hd small] with s pass
  intro hs r hr F E e g
  have pe : 0 < e := by unfold e; positivity
  have se : e ≤ e₀ := by
    unfold e
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ p₀).mp (bound.trans (le_self_pow₀ ox (by decide : (24 : ℕ) ≠ 0)))
  have room : H * e ≤ δ / 4 := by
    apply (mul_le_mul_of_nonneg_right cap pe.le).trans
    rw [show x * e = 1 / x ^ 23 by unfold e; field_simp]
    exact (one_div_le_one_div_of_le (by positivity) (power_mono ox (by decide : 17 ≤ 23))).trans
      small
  let valid := fun z => g z ∈ Icc (3 * α * e) (T * e) ∧ horizontalFlat (complete t L) M e α z
  let loss := ENNReal.ofReal (ε / 4 * (n - L ^ 2 : ℝ) / e ^ 2)
  have test : PairLimit g valid (3 / e ^ 2) loss :=
    fun {_ _} => pairs c hl opt hp hd pe se room
  have reach : Icc (-10) (L + 10) ⊆ Icc s r :=
    Icc_subset_Icc (by linarith [show 0 < x ^ 25 by positivity])
      (by linarith [show 0 < x ^ 25 by positivity])
  obtain ⟨D, budget, _, sample⟩ := pass hs r hr F
  intro a ha₀
  obtain ⟨V, mv, size, good⟩ := sample a ha₀
  refine ⟨V, mv, size, ?_⟩
  intro h step G I mG mi inside keep p q A
  have obs := reach (show a ∈ Icc (-10) (L + 10) from
    ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩)
  have first := launch_id mG |h|
  have second := translate_launch mG h
  have mp : Measurable p := flight_measurable cv first.measurable
  have mq : Measurable q := flight_measurable cv second.measurable
  have ma : MeasurableSet A := (measurableSet_Icc.preimage (mg.comp mp)).inter
    (measurableSet_Icc.preimage (mg.comp mq))
  have small' : 1 / x ^ 17 ≤ 1 / 2 := by linarith
  have lp := sample_marginal budget cv obs (by positivity) small' first
    (fun y hy => (good _ (keep y hy).1.1 (keep y hy).1.2).1) mi (inside.trans reach)
  have lq := sample_marginal budget cv obs (by positivity) small' second
    (fun y hy => (good _ (keep y hy).2.1 (keep y hy).2.2).1) mi (inside.trans reach)
  have estimate := push_pair (A := A) test mg mp mq lp lq (MeasurePreserving.id _)
    (flight_injective F a) (by
      filter_upwards [ae_restrict_mem ma, ae_restrict_of_ae (path_mem mi mG)] with z angles hz
      obtain ⟨u, v⟩ := keep _ hz.2
      have time := inside hz.1
      obtain ⟨_, flat, space⟩ := good _ u.1 u.2
      refine ⟨⟨angles.1, flat _ time⟩, ⟨angles.2, (good _ v.1 v.2).2.1 _ time⟩, rfl, ?_⟩
      have near : |z.2 + h - z.2| ≤ x ^ 48 := by simpa using step
      have dist := space _ near _ time
      change |move F a z.1 (z.2 + h) - move F a z.1 z.2| ≤ 3 / e ^ 2
      rw [show 3 / e ^ 2 = 3 * x ^ 48 by unfold e; field_simp]
      have width := power_mono ox (by decide : 25 ≤ 48)
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp near).1, (abs_le.mp dist).1, width],
        by linarith only [(abs_le.mp near).2, (abs_le.mp dist).2, width]⟩)
  apply estimate.trans
  have factor : ENNReal.ofReal (1 + 4 * (1 / x ^ 17)) ≤ 2 :=
    (ENNReal.ofReal_le_ofReal (by linarith : 1 + 4 * (1 / x ^ 17) ≤ 2)).trans_eq (by norm_num)
  apply (mul_le_mul_left (mul_le_mul_right factor 2) loss).trans
  unfold loss
  rw [show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  apply le_of_eq
  congr 1
  ring

end SquarePacking.SquareCovering.Sharp
