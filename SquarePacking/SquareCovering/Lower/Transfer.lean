module

public import SquarePacking.SquareCovering.Lower.Mesh
public import SquarePacking.SquareCovering.Lower.PeriodicTest
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing between tile angles and the bounded mesh field -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

/-- Distance from the sampled orientation to an upright grid. -/
def meshTilt (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :=
  orientationDist (sample t L p) 0

theorem meshTilt_range (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :
    meshTilt t L p ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold meshTilt orientationDist; positivity,
    (orientationDist_le_pi_div_four _ _).trans (by linarith [Real.pi_lt_four])⟩

theorem measurable_meshTilt (t : Fin n → UnitSquare) (L : ℝ) : Measurable (meshTilt t L) :=
  (measurable_of_countable (fun z => orientationDist (mesh t L z) 0)).comp
    (measurable_fst.floor.prodMk measurable_snd.floor)

namespace Control

theorem tilt_error (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (p : Point) {i : Fin n} (hi : p ∈ (t i).closedTile) :
    |(t i).inclination ^ 2 - meshTilt t L p ^ 2| ≤ 2 * f p := by
  let q : UnitSquare := ⟨p, sample t L p⟩
  have eq : meshTilt t L p = q.inclination := q.inclination_eq_orientationDist.symm
  rw [eq, sq_sub_sq, abs_mul, abs_of_nonneg
    (add_nonneg (t i).inclination_nonneg q.inclination_nonneg)]
  have cmp := (abs_inclination_sub_le (t i) q).trans (h.sample_le c hl p hi)
  exact mul_le_mul (by linarith [inclination_le_one (t i), inclination_le_one q]) cmp
    (abs_nonneg _) (by norm_num)

/-- A full-plane bound, including the portions of boundary pixels
outside the square. There the exterior grid has zero tilt. -/
theorem mesh_energy (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L) :
    Integrable (fun p => meshTilt t L p ^ 2) ∧
    (∫ p, meshTilt t L p ^ 2) ≤ (∫ p, f p) ^ 2 + 2 * ∫ p, f p := by
  let B (p : Point) := col f p.1 * row f p.2 + 2 * f p
  have ib : Integrable B := (h.cols.1.mul_prod h.rows.1).add (h.integrable.const_mul 2)
  have cmp : ∀ᵐ p : Point, meshTilt t L p ^ 2 ≤ B p := by
    filter_upwards [h.projections hl c] with p hp
    by_cases inside : p ∈ rect L L
    · obtain ⟨i, hi⟩ := c p inside
      obtain ⟨u, v⟩ := hp i hi
      have prod := mul_le_mul u v (t i).inclination_nonneg (h.col_nonneg _)
      unfold B
      linarith only [prod, (abs_le.mp (h.tilt_error c hl p hi)).1]
    · have b : meshTilt t L p ≤ f p :=
        h.compare (pixel_near p) (near_disk (by simp)) (c.label hl _) (label_outside t hl inside)
      obtain ⟨a, d⟩ := meshTilt_range t L p
      unfold B
      linarith only [b, mul_le_mul_of_nonneg_left d a, h.nonneg p,
        mul_nonneg (h.col_nonneg p.1) (h.row_nonneg p.2)]
  have hi : Integrable (fun p => meshTilt t L p ^ 2) :=
    ib.mono' ((measurable_meshTilt t L).pow_const 2).aestronglyMeasurable
      (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using cmp)
  refine ⟨hi, (integral_mono_ae hi ib cmp).trans_eq ?_⟩
  unfold B
  have ip : Integrable (fun p : Point => col f p.1 * row f p.2) := h.cols.1.mul_prod h.rows.1
  rw [integral_add ip (h.integrable.const_mul 2), integral_const_mul,
    Measure.volume_eq_prod, integral_prod_mul, h.cols.2, h.rows.2, sq]
  rfl

/-- Full-tile integrals retain multiplicity. Only the owner contributions
are compared with the mesh, and all remainders together cost at most `E`. -/
theorem weighted_compare (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    {φ : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K) (mφ : Measurable φ)
    (bound : ∀ a ∈ Icc (0 : ℝ) 1, φ a ∈ Icc 0 (a ^ 2))
    (cmp : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, φ a - φ b ≤ K * |a ^ 2 - b ^ 2|)
    {ψ : ℝ → ℝ} (m : Measurable ψ) (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) :
    (∑ i, φ (t i).inclination * ∫ p in (t i).closedTile, ψ p.2) ≤
      (∫ p in rect L L, φ (meshTilt t L p) * ψ p.2) + (2 * K) * (∫ p, f p) + (n - L ^ 2) := by
  let F (p : Point) := φ (meshTilt t L p) * ψ p.2
  have hi : Integrable F := (h.mesh_energy c hl).1.mono'
    ((mφ.comp (measurable_meshTilt t L)).mul (m.comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (bound _ (meshTilt_range t L p)).1 (b p.2).1)]
      have r := bound _ (meshTilt_range t L p)
      exact (mul_le_of_le_one_right r.1 (b _).2).trans r.2)
  have each (i : Fin n) :
      φ (t i).inclination * (∫ p in (t i).closedTile, ψ p.2) ≤
        (∫ p in owned t L i, F p) + (2 * K) * (∫ p in owned t L i, f p) +
        volume.real (remainder t L i) := by
    have r := bound _ ⟨(t i).inclination_nonneg,inclination_le_one (t i)⟩
    let g (p : Point) := φ (t i).inclination * ψ p.2
    have ig : IntegrableOn g (t i).closedTile :=
      (Stripe.on_tile (t i) (g := fun p => ψ p.2)
        (m.comp measurable_snd) (fun p => b p.2)).const_mul _
    have sub := (owned_subset t L i).trans inter_subset_right
    have own := setIntegral_mono_on (ig.mono_set sub)
      (hi.add (h.integrable.const_mul (2 * K))).integrableOn (measurable_owned t L i) (by
        intro p hp
        have err := (cmp _ ⟨(t i).inclination_nonneg,inclination_le_one (t i)⟩ _
          (meshTilt_range t L p)).trans (mul_le_mul_of_nonneg_left
            (h.tilt_error c hl p (sub hp)) hk)
        have a := mul_le_mul_of_nonneg_right err (b p.2).1
        have k := mul_le_mul_of_nonneg_left (b p.2).2 (mul_nonneg hk (h.nonneg p))
        change φ (t i).inclination * ψ p.2 ≤ φ (meshTilt t L p) * ψ p.2 + 2 * K * f p
        linarith only [a, k])
    have aux : remainder t L i ⊆ (t i).closedTile := sdiff_subset
    have rem := setIntegral_mono_on (ig.mono_set aux)
      (integrableOn_const (C := (1 : ℝ)) (ne_top_of_le_ne_top (by simp) (measure_mono aux)))
      (measurable_remainder t L i) (fun p _ =>
        (mul_le_of_le_one_right r.1 (b p.2).2).trans
          (r.2.trans (pow_le_one₀ (t i).inclination_nonneg (inclination_le_one _))))
    simp only [Pi.add_apply] at own
    rw [integral_add hi.integrableOn (h.integrable.const_mul (2 * K)).integrableOn,
      integral_const_mul (2 * K)] at own
    rw [setIntegral_const, smul_eq_mul, mul_one, remainder,
      setIntegral_sdiff (measurable_owned t L i) ig sub] at rem
    rw [← integral_const_mul]
    change (∫ p in (t i).closedTile, g p) ≤ _
    unfold remainder
    linarith only [rem, own]
  apply (Finset.sum_le_sum fun i _ => each i).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    c.integral_owned (fun _ => hi.integrableOn),
    c.integral_owned (fun _ => h.integrable.integrableOn),
    (c.integral_density hl).2.2]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral h.integrable (ae_of_all _ h.nonneg)) (by positivity)) _) _

theorem weighted_energy (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    {ψ : ℝ → ℝ} (m : Measurable ψ) (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) :
    (∑ i, (t i).inclination ^ 2 * ∫ p in (t i).closedTile, ψ p.2) ≤
      (∫ p in rect L L, meshTilt t L p ^ 2 * ψ p.2) + 2 * (∫ p, f p) + (n - L ^ 2) := by
  simpa only [mul_one] using h.weighted_compare c hl (φ := fun a => a ^ 2)
    (show (0 : ℝ) ≤ 1 by norm_num) (by fun_prop)
    (fun a _ => ⟨sq_nonneg a, le_rfl⟩)
    (fun a _ b _ => by simpa only [one_mul] using le_abs_self (a ^ 2 - b ^ 2)) m b

end Control

/-- A bounded-field form of the one-sided test. Subsequent estimates may
work on the mesh. They need not sum errors against the tile multiplicity. -/
theorem mesh_stripe :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, 1 ≤ L →
      Covers t (rect L L) → ∀ {ψ : ℝ → ℝ} {M : ℝ≥0},
      LipschitzWith M ψ → (∀ y, ψ y ∈ Icc (0 : ℝ) 1) →
      let δ := (⌈L⌉₊ : ℝ) - L
      δ * (∫ y in Icc 0 L, ψ y) ≤ (∫ p in rect L L, meshTilt t L p ^ 2 * ψ p.2) +
        K * (1 + δ * M * L) * (n - L ^ 2) := by
  obtain ⟨C, hc, bound⟩ := exists_control
  refine ⟨2 * (C + 1), by positivity, fun {n t L} hl c {ψ M} lip b => ?_⟩
  intro δ
  have hL := zero_lt_one.trans_le hl
  obtain ⟨f, h, cost⟩ := bound hL.le c
  have hd : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil L)
  have he : 0 ≤ (n : ℝ) - L ^ 2 := by simpa [sq] using c.area_le_card hL.le hL.le
  have first : (∑ i, (t i).inclination) ≤ (C + 1) * L * (n - L ^ 2) := by
    linarith only [h.first hL.le c, mul_le_mul_of_nonneg_left cost hL.le,
      mul_le_mul_of_nonneg_right hl he]
  have test := c.weighted_stripe hL lip b
  have err := mul_le_mul_of_nonneg_left first (show 0 ≤ 2 * δ * M by positivity)
  unfold δ at err ⊢
  linarith only [test, h.weighted_energy c hL.le lip.continuous.measurable b, cost, err]

end SquarePacking.SquareCovering
