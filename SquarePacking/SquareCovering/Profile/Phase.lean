module

public import SquarePacking.SquareCovering.Profile.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total loss of the two center phases relative to the upright grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {s L : ℝ} {n : ℕ} {t : Fin n → UnitSquare} {f : Point → ℝ}

private theorem cut_energy (hl : 0 ≤ L) (c : Covers t (rect L L)) (h : Control t L f)
    (hs : 0 < s) (one : ∀ p, f p ≤ 1) :
    ∑ i, ramp s (t i).inclination * (t i).inclination ^ 2 ≤
      energy t L (4 * s) + 2 * (∫ p, f p) + 3 * (n - L ^ 2) := by
  let U p := truncated (4 * s) (meshTilt t L p)
  have iu : Integrable U := truncated_integrable h hl c _
  have bd p : |U p| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ U p from truncated_nonneg ..)]
    unfold U truncated
    split
    · exact pow_le_one₀ (meshTilt_range ..).1 (meshTilt_range ..).2
    exact zero_le_one
  have each (i : Fin n) : ramp s (t i).inclination * (t i).inclination ^ 2 ≤
      (∫ p in (t i).closedTile, U p) + 2 * ∫ p in (t i).closedTile, f p := by
    have v (p) (hp : p ∈ (t i).closedTile) :
        ramp s (t i).inclination * (t i).inclination ^ 2 ≤ U p + 2 * f p := by
      have a := h.tilt_error c hl p hp
      have x := (t i).inclination_nonneg
      have b := mul_le_of_le_one_left (sq_nonneg (t i).inclination)
        (ramp_range hs (t i).inclination).2
      unfold U truncated
      split
      · linarith only [b, (abs_le.mp a).2]
      next big =>
        rcases le_total (2 * s) (t i).inclination with high | low
        · rw [ramp_high high hs, zero_mul, zero_add]
          exact mul_nonneg (by norm_num) (h.nonneg p)
        have k : 2 * (t i).inclination ≤ meshTilt t L p := by linarith
        linarith only [b, (abs_le.mp a).1, sq_nonneg (t i).inclination,
          pow_le_pow_left₀ (by positivity) k 2]
    have b := setIntegral_mono_on (integrableOn_const (by simp))
      (iu.integrableOn.add (h.integrable.integrableOn.const_mul 2))
      (t i).isClosed_closedTile.measurableSet v
    simp only [Pi.add_apply, setIntegral_const, measureReal_def, UnitSquare.volume_closedTile,
      ENNReal.toReal_one, one_smul, integral_add iu.integrableOn
        (h.integrable.integrableOn.const_mul 2), integral_const_mul] at b
    exact b
  have x := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at x
  have u := (abs_le.mp (collect hl c (fun _ => iu.integrableOn) bd)).2
  have z := (abs_le.mp (collect hl c (M := 1) (fun _ => h.integrable.integrableOn)
    fun p => by rw [abs_of_nonneg (h.nonneg p)]; exact one p)).2
  change _ ≤ (∫ p in rect L L, U p) + 2 * (∫ p, f p) + 3 * (n - L ^ 2)
  linarith only [u, x, z, setIntegral_le_integral (s := rect L L) h.integrable
    (ae_of_all _ h.nonneg)]

private def wallTest (d : TransportDirection) (L : ℝ) (p : Point) :=
  background L (d.physical.symm p)

private theorem wall_on (d : TransportDirection) (L) : Continuous (wallTest d L) :=
  (bg_cont L).comp d.physical.symm.continuous

private theorem wall_owner (hl : 1 ≤ L) (hs : 0 < s) (one : s ≤ 1) (d : TransportDirection)
    (i : Fin n) :
    let q := t i
    let w := ramp s q.inclination
    loss d q + w * (∫ p in owned t L i, wallTest d L p) ≤
      1 + 11/s * q.inclination + 48 * L * (w * q.inclination ^ 2) +
      25 * L * volume.real (remainder t L i) := by
  intro q w
  have wr : w ∈ Icc (0 : ℝ) 1 := ramp_range hs _
  have qn : 0 ≤ q.inclination := q.inclination_nonneg
  have l := zero_lt_one.trans_le hl
  rcases (owned t L i).eq_empty_or_nonempty with no | ⟨p, hp⟩
  · simp only [remainder, no, sdiff_empty, setIntegral_empty, measureReal_def,
      UnitSquare.volume_closedTile, ENNReal.toReal_one, mul_zero, add_zero, mul_one]
    linarith only [hl, (loss_bounds d q).2, show 0 ≤ 11/s * q.inclination by positivity,
      mul_nonneg (by positivity : 0 ≤ 48 * L) (mul_nonneg wr.1 (sq_nonneg q.inclination))]
  have sub := owned_subset t L i hp
  have inQ (z : Point) (hz : z ∈ q.closedTile) :
      d.physical.symm z ∈ (d.sectionTile q).closedTile := by
    simpa only [d.closedTile_sectionTile, mem_preimage, d.physical.apply_symm_apply] using hz
  have inR : d.physical.symm p ∈ rect L L := (physical_rect d L _).mp (by simpa using sub.1)
  have wide := fun z hz => tile_range hl inR (inQ p sub.2) (p := z) hz
  have full := tile_background hs one d q wide
  have eq := (physical_preserves d).setIntegral_preimage_emb (physical_emb d) (wallTest d L)
    q.closedTile
  simp only [wallTest, d.physical.symm_apply_apply] at eq
  rw [d.closedTile_sectionTile, eq] at full
  have ix : IntegrableOn (wallTest d L) q.closedTile :=
    (wall_on d L).continuousOn.integrableOn_compact q.isCompact_closedTile
  have rem : |(∫ z in q.closedTile, wallTest d L z) - ∫ z in owned t L i, wallTest d L z| ≤
      25 * L * volume.real (remainder t L i) := by
    rw [← setIntegral_sdiff (measurable_owned t L i) ix
      ((owned_subset t L i).trans inter_subset_right), ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono sdiff_subset)
      (by simp)) fun z hz => (Real.norm_eq_abs _).le.trans (bg_le hl (wide _ (inQ z hz.1)))
  have e := mul_le_mul_of_nonneg_left (abs_le.mp rem).1 wr.1
  change loss d q + w * (∫ z in q.closedTile, wallTest d L z) ≤ _ at full
  linarith only [e, full, mul_le_of_le_one_left (show 0 ≤ 25 * L * volume.real
    (remainder t L i) by positivity) wr.2]

private theorem restore (hl : 1 ≤ L) (hs : 0 < s) (c : Covers t (rect L L))
    (h : Control t L f) (d : TransportDirection) :
    L^2 ≤ (∑ i, ramp s (t i).inclination * ∫ p in owned t L i, wallTest d L p) +
      25 * L * (1/s * ∫ p, f p) := by
  let B x := 1 - ramp s (orientationDist x 0)
  have lip (x y) : |B x - B y| ≤ 1/s * orientationDist x y := by
    unfold B
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    apply (ramp_lip hs ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e := orientationDist_triangle y x 0
    rw [show orientationDist y x = orientationDist x y by
      simp only [orientationDist, dist_comm]] at e
    rw [abs_le]
    constructor <;> linarith only [e, orientationDist_triangle x y 0]
  have mb : Measurable B := by
    have l : LipschitzWith ⟨1/s, by positivity⟩ B := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      exact (lip ..).trans
        (mul_le_mul_of_nonneg_left (orientationDist_le_abs_sub ..) (by positivity))
    exact l.continuous.measurable
  let b := B ∘ angle t L d
  have move : Moves b (1/s * ∫ p, f p) :=
    moves_angle h (zero_le_one.trans hl) c d (by positivity) lip
  have range (x) : B x ∈ Icc (0 : ℝ) 1 := by
    have e := ramp_range hs (orientationDist x 0)
    unfold B
    constructor <;> linarith only [e.1, e.2]
  have bb p : |b p| ≤ 1 := (abs_of_nonneg (range _).1).le.trans (range _).2
  have off (p) (hp : p ∉ rect L L) : b p = 0 := by
    simp [b, B, angle_off t d hp, orientationDist, ramp_low hs.le hs]
  have me : Measurable b := mb.comp (angle_measurable ..)
  have cost := bg_shift hl me bb off move
  let W p := (1 - b (d.physical.symm p)) * wallTest d L p
  have e := (physical_preserves d).setIntegral_preimage_emb (physical_emb d) W (rect L L)
  rw [show d.physical ⁻¹' rect L L = rect L L from Set.ext (physical_rect d L)] at e
  change (∫ p in rect L L, W (d.physical p)) = _ at e
  have w (p) : W (d.physical p) = background L p - b p * background L p := by
    simp [W, wallTest, sub_mul]
  simp_rw [w] at e
  have ib : IntegrableOn (background L) (rect L L) :=
    (bg_cont L).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_sub ib (bg_int hl me bb), bg_integral (zero_le_one.trans hl)] at e
  have own (i : Fin n) (p) (hp : p ∈ owned t L i) :
      W p = ramp s (t i).inclination * wallTest d L p := by
    simp [W, b, angle, ownerAngle_eq hp, B, UnitSquare.inclination_eq_orientationDist]
  have wi (i : Fin n) : IntegrableOn W (owned t L i) :=
    by
      have z : IntegrableOn (fun p => ramp s (t i).inclination * wallTest d L p) (owned t L i) :=
        (((wall_on d L).continuousOn.integrableOn_compact (t i).isCompact_closedTile).mono_set
          ((owned_subset t L i).trans inter_subset_right)).const_mul _
      exact z.congr_fun (fun p hp => (own i p hp).symm) (measurable_owned t L i)
  have total : (∑ i, ramp s (t i).inclination * ∫ p in owned t L i, wallTest d L p) =
      ∫ p in rect L L, W p := by
    rw [← c.integral_owned wi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurable_owned ..) fun p hp => (own i p hp).symm
  rw [total]
  change _ = (∫ p in rect L L, W p) at e
  linarith only [e, cost]

theorem phase_bound :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L A s : ℝ},
      1 ≤ L → Covers t (rect L L) → 1 ≤ A → (n : ℝ) - L ^ 2 ≤ A → 0 < s → s ≤ 1 →
      (∑ i, defect (t i)) ≤ K * L * (A/s + energy t L (4 * s)) := by
  obtain ⟨C, hc, ctrl⟩ := exists_control
  obtain ⟨D, hd, moment⟩ := angular_moments
  let K := 200 * (C+D+1)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2 * K, by positivity, fun {n t L A s} hl c ha he hs one => ?_⟩
  have l := zero_lt_one.trans_le hl
  have a := zero_lt_one.trans_le ha
  obtain ⟨f₀, h₀, cheap⟩ := ctrl l.le c
  obtain ⟨f, h, top, cost⟩ := cap h₀
  have fb := cost.trans (cheap.trans (mul_le_mul_of_nonneg_left he hc.le))
  have u := cut_energy l.le c h hs top
  have z := (moment hl c).1.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have e := energy_nonneg t L (4 * s)
  have each (d : TransportDirection) : ∑ i, loss d (t i) ≤ K * L * (A/s + energy t L (4 * s)) := by
    have w := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      wall_owner (t := t) hl hs one d i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, (c.integral_density l.le).2.2] at w
    have b := restore hl hs c h d
    have x := mul_le_mul_of_nonneg_left u l.le
    have y := mul_le_mul_of_nonneg_left z (show 0 ≤ 1/s by positivity)
    have fst := mul_le_mul_of_nonneg_left fb (by positivity : 0 ≤ L * (1/s))
    have snd := mul_le_mul_of_nonneg_left fb l.le
    have al : A ≤ L * A := le_mul_of_one_le_left a.le hl
    have sl : L * A ≤ L * (A/s) := mul_le_mul_of_nonneg_left
      (le_div_self a.le hs one) l.le
    have q := mul_le_mul_of_nonneg_left he l.le
    unfold K
    simp only [div_eq_mul_inv] at *
    linarith only [w, b, x, y, fst, snd, al, sl, q, he,
      mul_le_mul_of_nonneg_left sl hc.le, mul_nonneg hd.le
        (show 0 ≤ L * (A * s⁻¹) by positivity), mul_nonneg l.le e,
      mul_nonneg (mul_nonneg hc.le l.le) e, mul_nonneg (mul_nonneg hd.le l.le) e,
      mul_pos l a, show 0 ≤ C * L * (A * s⁻¹) by positivity]
  simp only [defect, Finset.sum_add_distrib]
  linarith only [each .vertical, each .horizontal]

end SquarePacking.SquareCovering.Profile
