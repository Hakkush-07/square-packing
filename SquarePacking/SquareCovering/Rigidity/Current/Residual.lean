module

public import SquarePacking.SquareCovering.Rigidity.Current.Mix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The transport equation for the smoothed owner field -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open Fourier

variable {n m : ℕ} {t : Fin n → UnitSquare} {d : TransportDirection} {L A : ℝ}
  {f : Point → ℝ}

private theorem act_add {k : Point → ℝ} (h : Tap k m A) {F G : Point → ℂ} {B C : ℝ}
    (mf : Measurable F) (mg : Measurable G) (bf : ∀ p, ‖F p‖ ≤ B) (bg : ∀ p, ‖G p‖ ≤ C)
    (z : Point) : act k (fun p => F p + G p) z = act k F z + act k G z := by
  simp only [act, smul_add, integral_add (h.product mf bf z) (h.product mg bg z)]

theorem adjust_bounds (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) :
    let b := adjust (weight t L m d)
    Measurable b ∧ ∀ p, ‖b p‖ ≤ 1 := by
  refine ⟨(measurable_weight ..).sub measurable_const, fun p => ?_⟩
  have v : weight t L m d p ∈ Icc (0 : ℝ) 1 := cut_range ..
  rw [adjust, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [v.1, v.2]

private theorem split_current (hl : 0 ≤ L) (c : Covers t (rect L L)) (hm : 0 < (m : ℝ))
    (hy : Tap (gradient d m (0, 1)) m A) (z : Point) :
    let U := field t L m d
    let M := weight t L m d
    let H := rate ∘ velocity t L m d
    let K := profile d m
    let Y := gradient d m (0, 1)
    act Y (axial U M L) z =
        act Y U z - frequency 1 * act K (targetWave L) z - act Y (modulate (adjust M)) z ∧
      act K (forcing H M U L) z =
        act K (mix H M U) z + act K (targetWave L) z + act K (modulate (adjust M)) z := by
  intro U M H K Y
  obtain ⟨mc, bc⟩ := adjust_bounds t L m d
  have mb := mod_meas mc
  have bb (p : Point) : ‖modulate (adjust M) p‖ ≤ 1 := (mod_norm ..).le.trans (bc p)
  have mu : Measurable U := field_measurable ..
  have bu : ∀ p, ‖U p‖ ≤ 1 := field_bound c m d
  constructor
  · have sub (p : Point) : ‖U p - wall L p‖ ≤ 1 + 1 :=
      (norm_sub_le ..).trans (add_le_add (bu p) (wall_bound ..))
    exact (act_sub hy (F := fun p => U p - wall L p) (mu.sub (wall_measurable L))
      mb sub bb z).trans (by rw [act_sub hy mu (wall_measurable L) bu (wall_bound L),
        wall_deriv hl hm hy])
  · have mt : Measurable (targetWave L) :=
      wave_continuous.measurable.indicator (measurableSet_Icc.prod measurableSet_Icc)
    have bt (p : Point) : ‖targetWave L p‖ ≤ 1 := by
      by_cases e : p ∈ rect L L <;> simp [targetWave, e, wave_norm]
    obtain ⟨mm, bm⟩ := mixed_bound (measurable_rate.comp (velocity_measurable t L m d))
      (measurable_weight ..) mu (rate_norm t L m d) (weight_norm t L m d) bu
    have plus (p : Point) : ‖mix H M U p + targetWave L p‖ ≤
        radius m ^ 2 + radius m ^ 2 + 1 :=
      (norm_add_le ..).trans (add_le_add (bm p) (bt p))
    have hk := profile_tap d hm
    exact (act_add hk (F := fun p => mix H M U p + targetWave L p) (mm.add mt)
      mb plus bb z).trans (by rw [act_add hk mm mt bm bt])

/-- Costs of discarded pieces, restoring the background, transporting
transversely and moving the rate of rotation through the average. -/
def allowance (m : ℕ) (E F W A : ℝ) :=
  let a := A / m
  let T := 8 * √(m : ℝ) * F
  let D := 4 * radius m * F
  (4 * a + 5 * W) * E + (A * T + (a + W) * T) +
    (m * (4 * F) * a + (a * (m * (4 * F + radius m * T)) + 0 + a * (m * (4 * F)))) +
    W * (1 * (m * (D + radius m ^ 2 * T)) + (16 * F ^ 2) * a + 1 * (m * D))

theorem transport_cost (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hm : 4 ≤ (m : ℝ)) (ha : 0 < A)
    (hx : Tap (gradient d m (1, 0)) m (A / m))
    (hy : Tap (gradient d m (0, 1)) m (A / m))
    (h₁ : Tap (gradient d 1 (0, 1)) 1 A) :
    let V := potential t L m d
    let G := drift t L m d
    let H := rotation t L m d
    let F := ∫ p, f p
    Integrable (cost V G H) ∧ (∫ p, cost V G H p) ≤
      2 * allowance m (n - L ^ 2) F ‖frequency 1‖ A + A / m * (m * (4 * F)) := by
  intro V G H F
  let M := weight t L m d
  let B := velocity t L m d
  let r (p : Point) := fderiv ℝ V p (0, 1) + G p * fderiv ℝ V p (1, 0) + Complex.I * H p * V p
  have pf : 0 ≤ F := integral_nonneg h.nonneg
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have mv : Moves B (4 * F) := moves_angle h hl c d (by norm_num) (slope_lip m d)
  have mc : Moves M (8 * √(m : ℝ) * F) := moves_angle h hl c d (by positivity) (cut_lip m)
  have grad := mv.grad mp (by positivity) (velocity_measurable ..) (velocity_norm t L m d) hx
  have residual : Cost r (allowance m (n - L ^ 2) F ‖frequency 1‖ A) := by
    obtain ⟨mb, bb⟩ := adjust_bounds t L m d
    have a := owner_equation hl c d hm hx hy
    have b := cutoff_error mp hy h₁ mc.adjust (by positivity) mb bb
    have x := cross_cost h hl c mp hx (by positivity)
    have y := (angular_cost h hl c mp hy (by positivity)).mul (frequency 1)
    apply (((a.add b).add x).add y).congr
    intro z
    obtain ⟨e₁, e₂⟩ := split_current hl c mp hy z
    have li := local_of_bound (field_measurable ..) (field_bound c m d)
    unfold r V H potential rotation
    rw [e₁, e₂, smooth_deriv d mp li, smooth_deriv d mp li, smooth_eq]
    simp only [G, Function.comp_apply, Complex.real_smul, frequency]
    push_cast
    ring
  have i := residual.int.norm.const_mul 2
  have j : Integrable (fun z => |fderiv ℝ G z (1, 0)|) := grad.int.norm
  refine ⟨i.add j, ?_⟩
  change (∫ z, 2 * ‖r z‖ + |fderiv ℝ G z (1, 0)|) ≤ _
  rw [integral_add i j, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left residual.le (by norm_num)) grad.le

end Current

end Rigidity

end SquarePacking.SquareCovering
