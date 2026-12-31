module

public import SquarePacking.SquareCovering.Rigidity.Current.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error bounds for the transverse and rotation terms -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {m : ℕ} {k a M : Point → ℝ} {U : Point → ℂ} {A B C D P : ℝ}

theorem Cost.times {u : Point → ℝ} (h : Cost u A) (mu : Measurable U) (pos : 0 ≤ B)
    (b : ∀ z, ‖U z‖ ≤ B) : Cost (fun z => u z • U z) (A * B) := by
  apply Cost.of_le (h.int.aestronglyMeasurable.smul mu.aestronglyMeasurable)
    (h.int.norm.mul_const B)
  · apply ae_of_all
    intro z
    change ‖u z • U z‖ ≤ ‖u z‖ * B
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (b z) (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h.le pos

theorem mixed_bound (ma : Measurable a) (mm : Measurable M) (mu : Measurable U)
    (ba : ∀ p, ‖a p‖ ≤ B) (bm : ∀ p, ‖M p‖ ≤ 1) (bu : ∀ p, ‖U p‖ ≤ 1) :
    Measurable (mix a M U) ∧ ∀ p, ‖mix a M U p‖ ≤ B + B := by
  refine ⟨(ma.smul mu).sub (mod_meas (ma.mul mm)), fun p => ?_⟩
  apply (norm_sub_le ..).trans
  rw [norm_smul, mod_norm, Pi.mul_apply, norm_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (bu _)).trans (ba _))
    ((mul_le_of_le_one_right (norm_nonneg _) (bm _)).trans (ba _))

/-- Both exchanges share the same tilt and cutoff. The last term is
zero for the transverse derivative and small for the rotation term. -/
theorem mix_cost (h : Tap k m A) (hm : 0 < (m : ℝ))
    (ma : Measurable a) (mm : Measurable M) (mu : Measurable U)
    (ba : ∀ p, ‖a p‖ ≤ B) (bm : ∀ p, ‖M p‖ ≤ 1) (bu : ∀ p, ‖U p‖ ≤ 1)
    (ha : Moves a C) (hM : Moves M D) (pb : 0 ≤ B) (pc : 0 ≤ C) (pd : 0 ≤ D)
    (osc : Cost (fun p => (a * M) p • act k wave p) P) :
    Cost (fun p => a p • act k U p - act k (mix a M U) p)
      (A * (m * (C + B * D)) + P + A * (m * C)) := by
  have b₁ (p : Point) : ‖a p • U p‖ ≤ B := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bu p)).trans (ba p)
  have b₂ (p : Point) : ‖(a * M) p‖ ≤ B := by
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bm p)).trans (ba p)
  have s := h.exchange hm ha ma ba pc mu bu
  have r := h.exchange hm (ha.prod hM ma mm ba bm pb) (ma.mul mm) b₂ (by positivity)
    wave_continuous.measurable (fun p => (wave_norm p).le)
  apply ((r.add osc).sub s).congr
  intro p
  have e : act k (mix a M U) p =
      act k (fun q => a q • U q) p - act k (modulate (a * M)) p :=
    act_sub h (ma.smul mu) (mod_meas (ma.mul mm)) b₁
      (fun p => (mod_norm ..).le.trans (b₂ p)) p
  rw [e]
  unfold modulate
  abel

variable {n : ℕ} {t : Fin n → UnitSquare} {d : TransportDirection}
  {L : ℝ} {f : Point → ℝ}

theorem cross_cost (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hm : 0 < (m : ℝ)) (hx : Tap (gradient d m (1, 0)) m A) (ha : 0 ≤ A) :
    let F := ∫ p, f p
    let T := 8 * √(m : ℝ) * F
    let X := gradient d m (1, 0)
    let U := field t L m d
    let G := drift t L m d
    let B := velocity t L m d
    let M := weight t L m d
    Cost (fun p => G p • act X U p - act X (mix B M U) p)
      (m * (4 * F) * A + (A * (m * (4 * F + radius m * T)) + 0 + A * (m * (4 * F)))) := by
  intro F T X U G B M
  have pf : 0 ≤ F := integral_nonneg h.nonneg
  have mv : Moves B (4 * F) := moves_angle h hl c d (by norm_num) (slope_lip m d)
  have mc : Moves M T := moves_angle h hl c d (by positivity) (cut_lip m)
  have mb : Measurable B := velocity_measurable ..
  have bb : ∀ p, ‖B p‖ ≤ radius m := velocity_norm t L m d
  have osc : Cost (fun p => (B * M) p • act X wave p) 0 :=
    Cost.zero.congr fun p => by simp [X, wave_zero d hm]
  have pt : 0 ≤ T := by unfold T; positivity
  have a := mix_cost hx hm mb (measurable_weight ..) (field_measurable ..)
    bb (weight_norm t L m d) (field_bound c m d) mv mc (radius_nonneg m) (by positivity) pt osc
  have cu := potential_regular c hm d
  have ct : Continuous (act X U) := by
    have e : act X U = fun p => fderiv ℝ (potential t L m d) p (1, 0) := by
      funext p
      exact (smooth_deriv d hm (local_of_bound (field_measurable ..)
        (field_bound c m d)) p (1, 0)).symm
    rw [e]
    exact (cu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have b := (mv.change hm (by positivity) mb bb d).times ct.measurable ha
    (fun z => (hx.act_le (field_bound c m d) zero_le_one z).trans_eq (mul_one A))
  apply (b.add a).congr
  intro z
  change (G z - B z) • act X U z + (B z • act X U z - _) = _
  rw [sub_smul]
  abel

theorem angular_cost (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hm : 0 < (m : ℝ)) (hy : Tap (gradient d m (0, 1)) m A) (ha : 0 ≤ A) :
    let F := ∫ p, f p
    let T := 8 * √(m : ℝ) * F
    let D := 4 * radius m * F
    let U := field t L m d
    let H := rate ∘ velocity t L m d
    let M := weight t L m d
    Cost (fun p => H p • act (profile d m) U p - act (profile d m) (mix H M U) p)
      (1 * (m * (D + radius m ^ 2 * T)) + (16 * F ^ 2) * A + 1 * (m * D)) := by
  intro F T D U H M
  have pf : 0 ≤ F := integral_nonneg h.nonneg
  have rp := radius_nonneg m
  have mv : Moves H D := moves_angle h hl c d (by positivity) (rate_lift m d)
  have mc : Moves M T := moves_angle h hl c d (by positivity) (cut_lip m)
  have mh : Measurable H := measurable_rate.comp (velocity_measurable ..)
  have bh : ∀ p, ‖H p‖ ≤ radius m ^ 2 := rate_norm t L m d
  have pt : 0 ≤ T := by unfold T; positivity
  have pd : 0 ≤ D := by unfold D; positivity
  have ct : Continuous (act (profile d m) wave) := by
    rw [← smooth_eq]
    exact (smooth_regular d hm wave_continuous.locallyIntegrable).continuous
  exact mix_cost (profile_tap d hm) hm mh (measurable_weight ..) (field_measurable ..)
    bh (weight_norm t L m d) (field_bound c m d) mv mc (sq_nonneg _) pd pt
    ((rate_mass h hl c m d).times ct.measurable ha (wave_small hm hy))

end Current

end Rigidity

end SquarePacking.SquareCovering
