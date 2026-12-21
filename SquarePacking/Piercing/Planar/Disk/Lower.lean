module

public import SquarePacking.Piercing.Planar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Lower density in Euclidean disks by averaging a finite square -/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar.Disk

open HypercubePacking MeasureTheory Set Real Filter Topology
open scoped ENNReal

/-- Use the Euclidean metric on the coordinate plane with product volume. -/
abbrev Plane := HypercubePacking.Point 2

def radius (x : Plane) := ‖(WithLp.toLp 2 x : Euclidean 2)‖

def ball (r : ℝ) : Set Plane := {x | radius x ≤ r}

def LocallyFinite (X : Set Plane) := ∀ r : ℝ, (X ∩ ball r).Finite

def ratio (X : Set Plane) (r : ℝ) := ((X ∩ ball r).ncard : ℝ) / (π * r ^ 2)

def Pierces (X : Set Plane) := ∀ q : UnitCube 2, ∃ x ∈ X, x ∈ q.closedTile

theorem triangle (x y : Plane) : radius x ≤ radius y + radius (x - y) := by
  unfold radius
  rw [WithLp.toLp_sub]
  rw [norm_sub_rev]
  exact norm_le_norm_add_norm_sub _ _

theorem reverse (x y : Plane) : radius y ≤ radius x + radius (x - y) := by
  rw [show radius (x - y) = radius (y-x) by
    unfold radius; rw [← neg_sub, WithLp.toLp_neg, norm_neg]]
  exact triangle y x

theorem radius_sq (x : Plane) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [radius,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem measurable (r : ℝ) : MeasurableSet (ball r) :=
  measurableSet_le ((PiLp.volume_preserving_toLp (Fin 2)).measurable.norm) measurable_const

theorem volume_ball (r : ℝ) : volume (ball r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal π := by
  have e : ball r = (WithLp.toLp 2 : Plane → Euclidean 2) ⁻¹' Metric.closedBall 0 r := by
    ext
    simp [ball,radius,Metric.mem_closedBall]
  rw [e, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_closedBall_fin_two]

theorem area {r : ℝ} (hr : 0 ≤ r) : volume.real (ball r) = π * r ^ 2 := by
  simp [measureReal_def,volume_ball,ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal pi_pos.le,mul_comm]

theorem finite (r : ℝ) : volume (ball r) ≠ ⊤ := by rw [volume_ball]; finiteness

/-- A point p belongs to x+[0,L]² exactly for the origins x in this box. -/
private def origins (L : ℝ) (p : Plane) : Set Plane := Icc (fun i => p i - L) p

private theorem count {X : Set Plane} (hit : Pierces X) {R L : ℝ} (hl : 0 ≤ L)
    (F : Finset Plane) (eq : (F : Set Plane) = X ∩ ball R)
    {x : Plane} (hx : x ∈ ball (R - 2 * L)) :
    (closedNumber 2 L : ℝ) ≤ ∑ p ∈ F, (origins L p).indicator (fun _ => (1 : ℝ)) x := by
  classical
  simp only [indicator,Finset.sum_boole]
  norm_cast
  rw [← Fintype.card_coe]
  apply closedNumber_le_of_cover (fun p => p.val - x)
  intro q hq
  obtain ⟨p,hp,h⟩ := hit (q.translate x)
  rw [UnitCube.mem_translate_closed] at h
  have b := hq h
  have box (i) : 0 ≤ p i - x i ∧ p i - x i ≤ L := ⟨b.1 i,b.2 i⟩
  have small : radius (p - x) ≤ 2 * L := by
    apply (sq_le_sq₀ (show 0 ≤ radius (p - x) from norm_nonneg _) (by positivity)).mp
    rw [radius_sq]
    simp only [Pi.sub_apply]
    nlinarith [pow_le_pow_left₀ (box 0).1 (box 0).2 2,
      pow_le_pow_left₀ (box 1).1 (box 1).2 2]
  have mem : p ∈ F := by
    rw [← Finset.mem_coe,eq]
    change p ∈ X ∧ radius p ≤ R
    change radius x ≤ R - 2 * L at hx
    exact ⟨hp, by linarith [triangle p x]⟩
  have ok : x ∈ origins L p :=
    ⟨fun i => by dsimp; linarith [(box i).2],fun i => by linarith [(box i).1]⟩
  exact ⟨⟨p,Finset.mem_filter.mpr ⟨mem,ok⟩⟩,h⟩

theorem average {X : Set Plane} (loc : LocallyFinite X) (hit : Pierces X)
    {R L : ℝ} (hl : 0 ≤ L) (hr : 2 * L ≤ R) :
    (closedNumber 2 L : ℝ) * (π * (R - 2 * L) ^ 2) ≤ (X ∩ ball R).ncard * L ^ 2 := by
  classical
  let F := (loc R).toFinset
  let g (p : Plane) := (origins L p).indicator (fun _ => (1 : ℝ))
  have hg (p) : Integrable (g p) volume := by
    apply (integrable_indicator_iff (show MeasurableSet (origins L p) from measurableSet_Icc)).mpr
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have val (p) : ∫ x, g p x = L ^ 2 := by
    rw [show g p = (origins L p).indicator 1 from rfl,
      integral_indicator_one (show MeasurableSet (origins L p) from measurableSet_Icc)]
    simp [origins,measureReal_def,volume_Icc_pi,
      ENNReal.toReal_ofReal hl,pow_two]
  let f := (ball (R - 2 * L)).indicator (fun _ => (closedNumber 2 L : ℝ))
  have hf : Integrable f volume :=
    (integrable_indicator_iff (measurable _)).mpr (integrableOn_const (finite _))
  have comp : (∫ x, f x) ≤ ∫ x, ∑ p ∈ F, g p x := by
    apply integral_mono hf (integrable_finsetSum _ fun p _ => hg p)
    intro x
    by_cases hx : x ∈ ball (R - 2 * L)
    · rw [show f x = closedNumber 2 L from indicator_of_mem hx _]
      exact count hit hl F (loc R).coe_toFinset hx
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  unfold f at comp
  rw [integral_indicator_const _ (measurable _),area (by linarith), smul_eq_mul,
    integral_finsetSum F (fun p _ => hg p)] at comp
  simpa only [val, Finset.sum_const,nsmul_eq_mul,F,Set.ncard_eq_toFinset_card _ (loc R),
    mul_comm] using comp

/-- This form also covers point sets of infinite lower density. -/
theorem eventually_lower {X : Set Plane} (loc : LocallyFinite X) (hit : Pierces X)
    {c : ℝ} (hc : c < 2 / √3) : ∀ᶠ R in atTop, c < ratio X R := by
  have lim := tendsto_closed_density 2
  rw [density_eq] at lim
  obtain ⟨L,hl,lc⟩ := ((eventually_gt_atTop 0).and (lim.eventually (lt_mem_nhds hc))).exists
  let d := (closedNumber 2 L : ℝ) / L ^ 2
  have lim' : Tendsto (fun R : ℝ => d * (1-2 * L/R) ^ 2) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop (2 * L))).pow 2 |>.const_mul d
  filter_upwards [eventually_ge_atTop (2 * L), lim'.eventually (lt_mem_nhds lc)] with R hr h
  apply lt_of_lt_of_le h
  have rp : 0 < R := by linarith
  unfold ratio d
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < L ^ 2 from by positivity)).mp
  convert average loc hit hl.le hr using 1
  field_simp

end SquarePacking.Piercing.Planar.Disk
