module

public import SquarePacking.SquareCovering.Profile.Response
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the small angles against the fixed grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {a L M : ℝ} {n : ℕ} {t : Fin n → UnitSquare} {f g P R : Point → ℝ}

theorem collect (hl : 0 ≤ L) (c : Covers t (rect L L)) {U : Point → ℝ}
    (hi : ∀ i, IntegrableOn U (t i).closedTile) (bd : ∀ p, |U p| ≤ M) :
    |(∑ i, ∫ p in (t i).closedTile, U p) - ∫ p in rect L L, U p| ≤ M * (n - L ^ 2) := by
  rw [← c.integral_owned (fun i => (hi i).mono_set ((owned_subset t L i).trans inter_subset_right)),
    ← Finset.sum_sub_distrib, ← (c.integral_density hl).2.2, Finset.mul_sum, ← Real.norm_eq_abs]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← setIntegral_sdiff (measurable_owned t L i) (hi i)
    ((owned_subset t L i).trans inter_subset_right)]
  exact norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono sdiff_subset)
    (by simp)) (fun p _ => (Real.norm_eq_abs _).le.trans (bd p))

theorem cap (h : Control t L f) :
    ∃ u, Control t L u ∧ (∀ p, u p ≤ 1) ∧ (∫ p, u p) ≤ ∫ p, f p := by
  let u p := min (f p) 1
  have nn (p) : 0 ≤ u p := le_min (h.nonneg p) zero_le_one
  have i : Integrable u := h.integrable.mono'
    (h.integrable.aestronglyMeasurable.inf aestronglyMeasurable_const)
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (nn p)]; exact min_le_left ..)
  exact ⟨u, ⟨nn, i, fun _ _ _ _ _ x y a b => le_min (h.compare x y a b)
    ((orientationDist_le_pi_div_four _ _).trans (by linarith [Real.pi_lt_four]))⟩,
    fun _ => min_le_right .., integral_mono i h.integrable fun _ => min_le_left ..⟩

private def coeff (q : UnitSquare) :=
  if q.inclination ≤ 1 / 1000 then (1 - 4 * defect q) * q.inclination ^ 2 else -2

private theorem Mask.oscillation (k : Mask a g P R) (i : Integrable R) (q : UnitSquare) :
    2 * (∫ p in q.closedTile, signal P p) + coeff q * (∫ p in q.closedTile, P p ^ 2) ≤
      40000 * ∫ p in q.closedTile, R p := by
  unfold coeff
  split
  · exact k.tile_signal i q (by assumption)
  have u : IntegrableOn (signal P) q.closedTile :=
    (Complex.continuous_re.comp k.cont).continuousOn.integrableOn_compact q.isCompact_closedTile
  have v : IntegrableOn (fun p => P p ^ 2) q.closedTile :=
    (k.regular.continuous.pow 2).continuousOn.integrableOn_compact q.isCompact_closedTile
  have z := integral_mono u v (fun p => (le_abs_self _).trans (abs_signal P p))
  linarith only [z, show 0 ≤ ∫ p in q.closedTile, R p from integral_nonneg k.nonneg]

private theorem Mask.pixel_bound (k : Mask a g P R) (ha : 0 < a) (tiny : a ≤ 1 / 10000)
    (q : UnitSquare) (p : Point) (gn : 0 ≤ g p) (err : |q.inclination ^ 2 - g p ^ 2| ≤ 2 * f p) :
    truncated a (g p) ≤ coeff q * P p ^ 2 + 16 * a^2 * defect q +
      10000000 * (R p + f p) := by
  have rn := k.nonneg p
  have fn : 0 ≤ f p := by linarith only [(abs_nonneg _).trans err]
  have lo := (k.range p).1
  have hi := (k.range p).2
  have sq := pow_le_one₀ lo hi (n := 2)
  have diff : |q.inclination ^ 2 * P p ^ 2 - g p ^ 2 * P p ^ 2| ≤ 2 * f p := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (P p))]
    exact (mul_le_of_le_one_right (abs_nonneg _) sq).trans err
  have low : truncated a (g p) ≤ q.inclination ^ 2 * P p ^ 2 + 2 * (R p + f p) := by
    unfold truncated
    split
    next h =>
      linarith only [k.low p h, (abs_le.mp diff).1, sq_nonneg (g p * (1 - P p))]
    exact add_nonneg (by positivity) (by positivity)
  have high (big : 2 * a < g p) : q.inclination ^ 2 * P p ^ 2 ≤ R p + 2 * f p := by
    linarith only [k.high p big, (abs_le.mp diff).2,
      mul_le_mul_of_nonneg_left (show P p ^ 2 ≤ P p by nlinarith only [lo, hi]) (sq_nonneg (g p))]
  have top : q.inclination ^ 2 * P p ^ 2 ≤ 4 * a^2 + (R p + 2 * f p) := by
    rcases le_or_gt (g p) (2 * a) with h | h
    · linarith only [rn, (abs_le.mp diff).2, pow_le_pow_left₀ gn h 2,
        mul_le_of_le_one_right (sq_nonneg (g p)) sq]
    exact (high h).trans (le_add_of_nonneg_left (by positivity))
  have dn := (defect_bounds q).1
  unfold coeff
  split
  · linarith only [low, mul_le_mul_of_nonneg_left top dn,
      mul_le_mul_of_nonneg_right (defect_bounds q).2 (show 0 ≤ R p + 2 * f p by positivity), rn, fn]
  next large =>
    have z : 1 / 1000000 ≤ q.inclination ^ 2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/1000) (le_of_not_ge large) 2]
    have e : q.inclination ^ 2 * P p ^ 2 ≤ 3 * (R p + f p) := by
      rcases le_or_gt (g p) (2 * a) with small | big
      · linarith only [rn, (abs_le.mp err).2,
          pow_le_pow_left₀ gn (small.trans (mul_le_mul_of_nonneg_left tiny (by norm_num))) 2,
          z, mul_le_of_le_one_right (sq_nonneg (q.inclination)) sq]
      linarith only [high big, rn, fn]
    linarith only [low, e, mul_le_mul_of_nonneg_right z (sq_nonneg (P p)),
      mul_nonneg (sq_nonneg a) dn, rn, fn]

private theorem Mask.single (k : Mask a (meshTilt t L) P R) (ha : 0 < a) (tiny : a ≤ 1 / 10000)
    (ir : Integrable R) (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L)) (i : Fin n) :
    let U := (t i).closedTile
    (∫ p in U, truncated a (meshTilt t L p)) + 2 * (∫ p in U, signal P p) ≤
      16 * a^2 * defect (t i) + 11000000 * (∫ p in U, R p + f p) := by
  intro U
  have hp : IntegrableOn (fun p => P p ^ 2) U :=
    (k.regular.continuous.pow 2).continuousOn.integrableOn_compact (t i).isCompact_closedTile
  have hi : IntegrableOn (fun _ => 16 * a^2 * defect (t i)) U :=
    integrableOn_const (by simp [U])
  have d := setIntegral_mono_on (truncated_integrable h hl c a).integrableOn
    (((hp.const_mul (coeff (t i))).add hi).add
      ((ir.integrableOn.add h.integrable.integrableOn).const_mul 10000000))
    (t i).isClosed_closedTile.measurableSet (fun p e =>
      k.pixel_bound ha tiny (t i) p (meshTilt_range ..).1 (h.tilt_error c hl p e))
  simp only [Pi.add_apply] at d
  have u : IntegrableOn (fun p => coeff (t i) * P p ^ 2 + 16 * a^2 * defect (t i)) U :=
    (hp.const_mul _).add hi
  have w : IntegrableOn (fun p => R p + f p) U := ir.integrableOn.add h.integrable.integrableOn
  rw [integral_add u (w.const_mul _), integral_add (hp.const_mul _) hi, integral_const_mul,
    setIntegral_const, integral_const_mul,
    integral_add ir.integrableOn h.integrable.integrableOn] at d
  rw [integral_add ir.integrableOn h.integrable.integrableOn]
  simp only [U, measureReal_def, UnitSquare.volume_closedTile, ENNReal.toReal_one, one_smul] at d ⊢
  linarith only [d, k.oscillation ir (t i),
    show 0 ≤ ∫ p in U, R p from integral_nonneg k.nonneg,
    show 0 ≤ ∫ p in U, f p from integral_nonneg h.nonneg]

theorem fixed_grid :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L A a : ℝ},
      1 ≤ L → Covers t (rect L L) → 1 ≤ A → (n : ℝ) - L ^ 2 ≤ A →
      0 < a → a ≤ 1 / 10000 → 1 ≤ a * L →
      energy t L a ≤ K * A + 16 * a^2 * ∑ i, defect (t i) := by
  obtain ⟨M, hm, make⟩ := multilevel
  obtain ⟨C, hc, ctrl⟩ := exists_control
  refine ⟨12000000 * (M+1) * (C+1), by positivity, fun {n t L A a} hl c ha he pa sa big => ?_⟩
  have l := zero_lt_one.trans_le hl
  obtain ⟨f₀, init, orig⟩ := ctrl l.le c
  obtain ⟨f, h, one, le⟩ := cap init
  obtain ⟨P, R, k, top, cost⟩ := make l.le c h pa (by linarith only [sa])
  have fb := le.trans (orig.trans (mul_le_mul_of_nonneg_left he hc.le))
  have rb : (∫ p, R p) ≤ M * (C * A) :=
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (norm_integral_le_integral_norm _))).trans
        (cost.le.trans (mul_le_mul_of_nonneg_left fb hm.le))
  have r := (setIntegral_le_integral (s := rect L L) cost.int
    (ae_of_all _ k.nonneg)).trans rb
  have b := k.boundary l pa big top cost.int
  have u := (abs_le.mp (collect l.le c (U := signal P) (M := 1)
    (fun i => (Complex.continuous_re.comp k.cont).continuousOn.integrableOn_compact
      (t i).isCompact_closedTile) (fun p => (abs_signal P p).trans
      ((norm_test P p).symm.le.trans (k.unit p))))).1
  have v := (abs_le.mp (collect l.le c (U := fun p => truncated a (meshTilt t L p)) (M := 1)
    (fun _ => (truncated_integrable h l.le c a).integrableOn) (fun p => by
      rw [abs_of_nonneg (truncated_nonneg ..)]
      unfold truncated
      split
      · exact pow_le_one₀ (meshTilt_range ..).1 (meshTilt_range ..).2
      exact zero_le_one))).1
  have i : Integrable (fun p => R p + f p) := cost.int.add h.integrable
  have w := (abs_le.mp (collect l.le c (U := fun p => R p + f p) (M := M+1)
    (fun _ => i.integrableOn) fun p => by
      rw [abs_of_nonneg (add_nonneg (k.nonneg p) (h.nonneg p))]
      exact add_le_add (top p) (one p))).2
  have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => k.single pa sa cost.int h l.le c j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have all := setIntegral_le_integral (s := rect L L) i
    (ae_of_all _ fun p => add_nonneg (k.nonneg p) (h.nonneg p))
  rw [integral_add cost.int h.integrable] at all
  have a0 := zero_lt_one.trans_le ha
  unfold energy
  linarith only [u, v, w, all, sum, r, b, fb, rb, he, ha, mul_le_mul_of_nonneg_left he hm.le,
    mul_pos hm a0, mul_pos hc a0, mul_pos hm (mul_pos hc a0)]

end SquarePacking.SquareCovering.Profile
