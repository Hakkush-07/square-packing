module

public import SquarePacking.CubePacking.Asymptotics.ConservationLimits
public import SquarePacking.CubePacking.Asymptotics.ChordPrism
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Quantitative matching at a positive-area contact

We use the first physical coordinate for height. A choice of sign on an intrinsic
axis permits both face normals to be measured in the same physical direction.
The graph of each face over a fixed transverse square is affine. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

namespace SquarePacking.HypercubePacking
namespace Junction

/-- A signed intrinsic axis. Its positive and negative end faces are at signed
coordinate one half and minus one half. -/
structure SignedAxis where
  axis : Fin 3
  positive : Bool

namespace SignedAxis

def sign (a : SignedAxis) : ℝ := if a.positive then 1 else -1
def normal (a : SignedAxis) (q : UnitCube 3) : Space := a.sign • q.faceNormal a.axis
def coord (a : SignedAxis) (q : UnitCube 3) (p : Point 3) : ℝ := a.sign * q.coord p a.axis

@[simp] theorem abs_sign (a : SignedAxis) : |a.sign| = 1 := by
  cases h : a.positive <;> simp [sign, h]
@[simp] theorem abs_coord (a : SignedAxis) (q : UnitCube 3) (p : Point 3) :
    |a.coord q p| = |q.coord p a.axis| := by simp [coord, abs_mul]
@[simp] theorem norm_normal (a : SignedAxis) (q : UnitCube 3) : ‖a.normal q‖ = 1 := by
  simp [normal, UnitCube.faceNormal, norm_smul, Real.norm_eq_abs]

def slope (a : SignedAxis) (q : UnitCube 3) (i : Fin 2) : ℝ := -(a.normal q i.succ / a.normal q 0)
def offset (a : SignedAxis) (q : UnitCube 3) (p : Point 3) (h : ℝ) : ℝ :=
  (h - a.coord q p) / a.normal q 0

def graph (a : SignedAxis) (q : UnitCube 3) (p : Point 3) (h : ℝ) (w : ℝ × ℝ) : ℝ :=
  a.offset q p h + a.slope q 0 * w.1 + a.slope q 1 * w.2

end SignedAxis

private def chart (p : Point 3) (w : ℝ × ℝ) (z : ℝ) : Point 3 :=
  p + Fin.cons z (MeasurableEquiv.finTwoArrow.symm w : Point 2)

private theorem chart_preserves_volume (p : Point 3) :
    MeasurePreserving (fun v : (ℝ × ℝ) × ℝ => chart p v.1 v.2) := by
  let f := Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hf : MeasurePreserving f volume volume :=
    (MeasurePreserving.id volume).prod ((volume_preserving_finTwoArrow ℝ).symm _)
  exact (measurePreserving_add_left volume p).comp
    (measurePreserving_verticalCoordinates.comp (hf.comp Measure.measurePreserving_swap))

private theorem coord_chart (a : SignedAxis) (q : UnitCube 3) (p : Point 3) (w : ℝ × ℝ) (z : ℝ) :
    a.coord q (chart p w z) = a.coord q p + a.normal q 0 * z +
      a.normal q 1 * w.1 + a.normal q 2 * w.2 := by
  have hs : chart p w z - q.center = (p - q.center) +
      Fin.cons z (MeasurableEquiv.finTwoArrow.symm w : Point 2) := by unfold chart; abel
  simp only [SignedAxis.coord, UnitCube.coord, hs, map_add, Pi.add_apply]
  rw [q.frame_apply_eq_sum (Fin.cons z (MeasurableEquiv.finTwoArrow.symm w : Point 2)),
    Fin.sum_univ_three]
  simp only [SignedAxis.normal, PiLp.smul_apply, smul_eq_mul, UnitCube.faceNormal_apply]
  change _ * (_ + (_ * z + _ * w.1 + _ * w.2)) = _
  ring

private theorem coord_sub_graph (a : SignedAxis) (q : UnitCube 3) (p : Point 3) (h : ℝ)
    (w : ℝ × ℝ) (z : ℝ) (hn : a.normal q 0 ≠ 0) :
    a.coord q (chart p w z) - h = a.normal q 0 * (z - a.graph q p h w) := by
  rw [coord_chart]
  simp only [SignedAxis.graph, SignedAxis.slope, SignedAxis.offset]
  change _ = _ * (z - ((h - _) / _ + -(_ / _) * w.1 + -(_ / _) * w.2))
  field_simp
  simp only [show (Fin.succ (0 : Fin 2)) = (1 : Fin 3) from rfl,
    show (Fin.succ (1 : Fin 2)) = (2 : Fin 3) from rfl]
  ring

private theorem chart_dist (p : Point 3) (w : ℝ × ℝ) (z : ℝ) {r : ℝ}
    (hz : |z| < r) (hu : |w.1| < r) (hv : |w.2| < r) : chart p w z ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_eq_norm, chart, add_sub_cancel_left,
    pi_norm_lt_iff ((abs_nonneg z).trans_lt hz)]
  intro i
  fin_cases i
  · exact hz
  · exact hu
  · exact hv

private theorem affine_patch_bound (p : Point 3) (a b : SignedAxis) (A B : UnitCube 3)
    (r : ℝ) (hr : 0 < r) {U : Set (Point 3)} (hU : MeasurableSet U) (hfin : volume U ≠ ⊤)
    (ordered : ∀ w ∈ Icc (-r, -r) (r, r), a.graph A p (1 / 2) w ≤ b.graph B p (-(1 / 2)) w)
    (gap : ∀ w ∈ Icc (-r, -r) (r, r), ∀ z ∈ Ioo (a.graph A p (1 / 2) w) (b.graph B p (-(1 / 2)) w),
      chart p w z ∈ U) :
    4*r^2*(b.offset B p (-(1 / 2)) - a.offset A p (1 / 2)) ≤ volume.real U ∧
      4*r^3*(|b.slope B 0 - a.slope A 0| + |b.slope B 1 - a.slope A 1|) ≤ volume.real U := by
  let f := a.graph A p (1 / 2)
  let g := b.graph B p (-(1 / 2))
  let I := Icc (-r, -r) (r, r)
  let c := b.offset B p (-(1 / 2)) - a.offset A p (1 / 2)
  let u := b.slope B 0 - a.slope A 0
  let v := b.slope B 1 - a.slope A 1
  have hd (w : ℝ × ℝ) : (g - f) w = c + u*w.1 + v*w.2 := by
    simp only [g, f, c, u, v, Pi.sub_apply, SignedAxis.graph]
    ring
  have hf : Continuous f := by unfold f SignedAxis.graph; fun_prop
  have hg : Continuous g := by unfold g SignedAxis.graph; fun_prop
  have hvol := volume_regionBetween_eq_integral (μ := volume)
    (hf.continuousOn.integrableOn_compact isCompact_Icc)
    (hg.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc ordered
  have hsub : regionBetween f g I ⊆ (fun y : (ℝ × ℝ) × ℝ => chart p y.1 y.2) ⁻¹' U :=
    fun _ hy => gap _ hy.1 _ hy.2
  have hle := measure_mono (μ := volume) hsub
  rw [(chart_preserves_volume p).measure_preimage hU.nullMeasurableSet, Measure.volume_eq_prod,
    hvol] at hle
  have hint := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  have hn : -r ≤ r := by linarith
  have he : (∫ w in I, (g-f) w) = ∫ x in -r..r, ∫ y in -r..r, c + u*x + v*y := by
    rw [show I = Icc (-r) r ×ˢ Icc (-r) r from (Set.Icc_prod_Icc _ _ _ _).symm,
      Measure.volume_eq_prod, setIntegral_prod]
    · simp_rw [hd, intervalIntegral.integral_of_le hn, integral_Icc_eq_integral_Ioc]
    · rw [← Measure.volume_eq_prod, Set.Icc_prod_Icc]
      exact (hg.sub hf).continuousOn.integrableOn_compact isCompact_Icc
  apply affine_face_gap hr
  · intro x hx y hy
    have h : 0 ≤ (g-f) (x,y) := sub_nonneg.mpr (ordered (x,y) ⟨⟨hx.1,hy.1⟩, hx.2,hy.2⟩)
    rwa [hd] at h
  · rwa [← he]

private theorem ray_distance {u v : Space} {a b : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : 1 ≤ a) (hb : 0 ≤ b) : ‖u-v‖ ≤ 2 * ‖a • u - b • v‖ := by
  have ha' := zero_le_one.trans ha
  have hd : |a-b| ≤ ‖a • u - b • v‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one, abs_of_nonneg ha',
      abs_of_nonneg hb] using abs_norm_sub_norm_le (a • u) (b • v)
  have he : a • (u-v) = (a • u - b • v) + (b-a) • v := by
    rw [smul_sub, sub_smul]
    abel
  have ht := norm_add_le (a • u - b • v) ((b-a) • v)
  rw [← he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha',
    hv, mul_one, abs_sub_comm b a] at ht
  nlinarith only [ht, hd, mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg (u-v))]

private theorem normal_distance (a b : SignedAxis) (A B : UnitCube 3) (ha : 0 < a.normal A 0)
    (hb : 0 < b.normal B 0) : ‖a.normal A - b.normal B‖ ≤
      2 * (|b.slope B 0 - a.slope A 0| + |b.slope B 1 - a.slope A 1|) := by
  let u := (a.normal A 0)⁻¹ • a.normal A
  let v := (b.normal B 0)⁻¹ • b.normal B
  have ha₁ : a.normal A 0 ≤ 1 := (le_abs_self _).trans <|
    (PiLp.norm_apply_le (a.normal A) 0).trans_eq (a.norm_normal A)
  have h := ray_distance (a.norm_normal A) (b.norm_normal B) ((one_le_inv₀ ha).mpr ha₁)
    (inv_nonneg.mpr hb.le)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ‖u-v‖ ≤ _
  have h₀ : (u-v) 0 = 0 := by simp [u, v, ha.ne', hb.ne']
  have he (j : Fin 2) : (u-v) j.succ = b.slope B j - a.slope A j := by
    simp [u, v, SignedAxis.slope, div_eq_inv_mul]
    ring
  have hn := EuclideanSpace.real_norm_sq_eq (u-v)
  rw [Fin.sum_univ_three, h₀, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl, he, he] at hn
  let t := b.slope B 0 - a.slope A 0
  let s := b.slope B 1 - a.slope A 1
  change ‖u-v‖ ≤ |t| + |s|
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  change ‖u-v‖ ^ 2 = 0 ^ 2 + t ^ 2 + s ^ 2 at hn
  nlinarith only [hn, sq_abs t, sq_abs s, mul_nonneg (abs_nonneg t) (abs_nonneg s)]

private theorem eventual_ball {X : Type*} [PseudoMetricSpace X] {p : X} {S : ℕ → X → Prop}
    (h : ∀ᶠ z : ℕ × X in atTop ×ˢ 𝓝 p, S z.1 z.2) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ Metric.ball p r, S n x := by
  obtain ⟨A, hA, V, hV, H⟩ := eventually_prod_iff.mp h
  obtain ⟨r, hr, hV'⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨r, hr, hA.mono fun _ hn _ hx => H hn (hV' hx)⟩

private theorem tendsto_normal_coord {α : Type*} {l : Filter α} {q : α → UnitCube 3}
    {Q : UnitCube 3} (ht : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters))
    (a : SignedAxis) (j : Fin 3) :
    Tendsto (fun n => a.normal (q n) j) l (𝓝 (a.normal Q j)) :=
  tendsto_const_nhds.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.tendsto.comp
    (UnitCube.tendsto_faceNormal ht _))

private theorem graph_near_contact {q : ℕ → UnitCube 3} {Q : UnitCube 3}
    (ht : Tendsto (fun n => (q n).parameters) atTop (𝓝 Q.parameters))
    (a : SignedAxis) (p : Point 3) {h : ℝ} (hp : a.coord Q p = h) (hn : 0 < a.normal Q 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) r, |a.graph (q n) p h w| < ρ := by
  have h₀ : Tendsto (fun n => a.coord (q n) p) atTop (𝓝 (a.coord Q p)) :=
    tendsto_const_nhds.mul (tendsto_pi_nhds.mp (UnitCube.tendsto_coord ht tendsto_const_nhds) _)
  have ho := (tendsto_const_nhds (x := h) |>.sub h₀).div (tendsto_normal_coord ht a 0) hn.ne'
  have hs (i : Fin 2) := ((tendsto_normal_coord ht a i.succ).div
    (tendsto_normal_coord ht a 0) hn.ne').neg
  have hG : Tendsto (fun z : ℕ × (ℝ × ℝ) => a.graph (q z.1) p h z.2)
      (atTop ×ˢ 𝓝 0) (𝓝 (a.graph Q p h 0)) :=
    ((ho.comp tendsto_fst).add (((hs 0).comp tendsto_fst).mul (continuous_fst.tendsto' _ _ rfl
      |>.comp tendsto_snd))).add (((hs 1).comp tendsto_fst).mul
        ((continuous_snd.tendsto' _ _ rfl).comp tendsto_snd))
  apply eventual_ball
  apply hG.abs.eventually_lt_const
  simpa [SignedAxis.graph, SignedAxis.offset, hp] using hρ

private theorem other_coords {q : ℕ → UnitCube 3} {Q : UnitCube 3}
    (ht : Tendsto (fun n => (q n).parameters) atTop (𝓝 Q.parameters))
    (a : SignedAxis) (p : Point 3) (h : ∀ j ≠ a.axis, |Q.coord p j| < 1 / 2) :
    ∀ᶠ z : ℕ × Point 3 in atTop ×ˢ 𝓝 p, ∀ j ≠ a.axis, |(q z.1).coord z.2 j| < 1 / 2 := by
  apply eventually_all.mpr
  intro j
  by_cases hj : j = a.axis
  · exact Eventually.of_forall fun _ hj' => (hj' hj).elim
  · exact ((tendsto_pi_nhds.mp (UnitCube.tendsto_coord (ht.comp tendsto_fst) tendsto_snd) j).abs
      |>.eventually_lt_const (h j hj)).mono fun _ hh _ => hh

theorem openTile_of_signed {a : SignedAxis} {q : UnitCube 3} {x : Point 3}
    (ha : |a.coord q x| < 1 / 2) (h : ∀ j ≠ a.axis, |q.coord x j| < 1 / 2) : x ∈ q.openTile := by
  rw [a.abs_coord] at ha
  exact UnitCube.mem_openTile.mpr fun j => if he : j = a.axis then he ▸ ha else h j he

/-- The relative interiors of two opposing faces meet at the marked point. The
chosen signed normals point in the positive height direction in this chart. -/
structure FaceContact {ι : Type*} (Q : ι → UnitCube 3) (i j : ι)
    (a b : SignedAxis) (p : Point 3) : Prop where
  distinct : i ≠ j
  lower_contact : a.coord (Q i) p = 1 / 2
  upper_contact : b.coord (Q j) p = -(1 / 2)
  lower_height : 0 < a.normal (Q i) 0
  upper_height : 0 < b.normal (Q j) 0
  lower_interior : ∀ l ≠ a.axis, |(Q i).coord p l| < 1 / 2
  upper_interior : ∀ l ≠ b.axis, |(Q j).coord p l| < 1 / 2
  isolated : ∀ k, k ≠ i → k ≠ j → p ∉ (Q k).closedTile

/-- The inequalities other than the two facing sides are inactive at this point. -/
def faceNeighborhood {ι : Type*} (q : ι → UnitCube 3) (i j : ι) (a b : SignedAxis)
    (y : Point 3) : Prop :=
  (∀ k, k ≠ i → k ≠ j → y ∉ (q k).closedTile) ∧
  (∀ l ≠ a.axis, |(q i).coord y l| < 1 / 2) ∧ (∀ l ≠ b.axis, |(q j).coord y l| < 1 / 2) ∧
  -(1 / 2) < a.coord (q i) y ∧ b.coord (q j) y < 1 / 2

theorem FaceContact.eventually_neighborhood {ι : Type*} [Finite ι] {q : ℕ → ι → UnitCube 3}
    {Q : ι → UnitCube 3} (ht : ∀ i,
      Tendsto (fun n => (q n i).parameters) atTop (𝓝 (Q i).parameters))
    {i j : ι} {a b : SignedAxis} {p : Point 3} (h : FaceContact Q i j a b p) {R : ℝ} (hR : 0 < R) :
    ∃ ρ > (0 : ℝ), ∀ᶠ n in atTop, ∀ y ∈ Metric.ball p ρ,
      y ∈ Metric.ball p R ∧ faceNeighborhood (q n) i j a b y := by
  let F : Filter (ℕ × Point 3) := atTop ×ˢ 𝓝 p
  have hcoord (c : SignedAxis) (k : ι) :
      Tendsto (fun z : ℕ × Point 3 => c.coord (q z.1 k) z.2) F (𝓝 (c.coord (Q k) p)) :=
    tendsto_const_nhds.mul (tendsto_pi_nhds.mp
      (UnitCube.tendsto_coord ((ht k).comp tendsto_fst) tendsto_snd) _)
  have hrest : ∀ᶠ z : ℕ × Point 3 in F,
      ∀ k, k ≠ i → k ≠ j → z.2 ∉ (q z.1 k).closedTile := by
    apply eventually_all.mpr
    intro k
    by_cases ei : k = i
    · exact Eventually.of_forall fun _ h => (h ei).elim
    by_cases ej : k = j
    · exact Eventually.of_forall fun _ _ h => (h ej).elim
    exact (UnitCube.eventually_outside_closedTile ((ht k).comp tendsto_fst) tendsto_snd
      (h.isolated k ei ej)).mono fun _ h _ _ => h
  have hpa := (hcoord a i).eventually_const_lt (show -(1 / 2) < a.coord (Q i) p by
    rw [h.lower_contact]; norm_num)
  have hpb := (hcoord b j).eventually_lt_const (show b.coord (Q j) p < 1 / 2 by
    rw [h.upper_contact]; norm_num)
  have hball : ∀ᶠ z : ℕ × Point 3 in F, z.2 ∈ Metric.ball p R :=
    tendsto_snd (Metric.ball_mem_nhds p hR)
  apply eventual_ball
  exact hball.and (hrest.and ((other_coords (ht i) a p h.lower_interior).and
    ((other_coords (ht j) b p h.upper_interior).and (hpa.and hpb))))

/-- At a relative-interior contact of two opposite faces, the approximating faces
match to first order in the actual uncovered volume. The chart may use either sign
of either intrinsic normal. The radius and the constants are uniform along the
sequence of packings. -/
theorem face_matching_at_contact {ι : Type*} [Finite ι] {q : ℕ → ι → UnitCube 3}
    {Q : ι → UnitCube 3} (ht : ∀ i,
      Tendsto (fun n => (q n i).parameters) atTop (𝓝 (Q i).parameters))
    (hd : ∀ n, Pairwise fun i j => Disjoint (q n i).openTile (q n j).openTile)
    {i j : ι} {a b : SignedAxis} {p : Point 3} (h : FaceContact Q i j a b p) {R : ℝ} (hR : 0 < R) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      let w := volume.real (Metric.ball p R \ ⋃ k, (q n k).closedTile)
      let d := b.offset (q n j) p (-(1 / 2)) - a.offset (q n i) p (1 / 2)
      0 ≤ d ∧ 4 * r ^ 2 * d ≤ w ∧ 4 * r ^ 3 * ‖a.normal (q n i) - b.normal (q n j)‖ ≤ 2*w := by
  obtain ⟨ρ, hρ, patch⟩ := h.eventually_neighborhood ht hR
  obtain ⟨s, hs, hA⟩ := graph_near_contact (ht i) a p h.lower_contact h.lower_height hρ
  obtain ⟨t, ht', hB⟩ := graph_near_contact (ht j) b p h.upper_contact h.upper_height hρ
  let r := min ρ (min s t) / 2
  have hr : 0 < r := half_pos (lt_min hρ (lt_min hs ht'))
  have hmin : r < min ρ (min s t) := half_lt_self (lt_min hρ (lt_min hs ht'))
  obtain ⟨hrρ, hrs, hrt⟩ := (lt_min_iff.mp hmin).imp_right lt_min_iff.mp
  have inBall {w : ℝ × ℝ} (hw : w ∈ Icc (-r,-r) (r,r)) {v : ℝ} (hv : r < v) :
      w ∈ Metric.ball (0 : ℝ × ℝ) v := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simpa [Real.dist_eq] using And.intro
      ((abs_le.mpr ⟨hw.1.1, hw.2.1⟩).trans_lt hv) ((abs_le.mpr ⟨hw.1.2, hw.2.2⟩).trans_lt hv)
  refine ⟨r, hr, ?_⟩
  filter_upwards [patch, hA, hB,
    (tendsto_normal_coord (ht i) a 0).eventually_const_lt h.lower_height,
    (tendsto_normal_coord (ht j) b 0).eventually_const_lt h.upper_height] with n hp hA' hB' ha₀ hb₀
  let A := q n i
  let B := q n j
  let U := Metric.ball p R \ ⋃ k, (q n k).closedTile
  let f := a.graph A p (1 / 2)
  let g := b.graph B p (-(1 / 2))
  have interiorPoint (w : ℝ × ℝ) (hw : w ∈ Icc (-r,-r) (r,r)) (z : ℝ) (hz : |z| < ρ) :=
    hp (chart p w z) (chart_dist p w z hz ((abs_le.mpr ⟨hw.1.1, hw.2.1⟩).trans_lt hrρ)
      ((abs_le.mpr ⟨hw.1.2, hw.2.2⟩).trans_lt hrρ))
  have ordered (w : ℝ × ℝ) (hw : w ∈ Icc (-r,-r) (r,r)) : f w ≤ g w := by
    by_contra! hrev
    let z := (f w + g w) / 2
    have h₁ := abs_lt.mp (hA' w (inBall hw hrs))
    have h₂ := abs_lt.mp (hB' w (inBall hw hrt))
    change -ρ < f w ∧ f w < ρ at h₁
    change -ρ < g w ∧ g w < ρ at h₂
    have hz : |z| < ρ := abs_lt.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    obtain ⟨_, _, hAi, hBj, ha', hb'⟩ := interiorPoint w hw z hz
    have low := coord_sub_graph a A p (1 / 2) w z ha₀.ne'
    have high := coord_sub_graph b B p (-(1 / 2)) w z hb₀.ne'
    have hlow : a.coord A (chart p w z) < 1 / 2 := by
      have H := mul_neg_of_pos_of_neg ha₀ (show z-f w < 0 by dsimp [z]; linarith)
      linarith only [low, H]
    have hhigh : -(1 / 2) < b.coord B (chart p w z) := by
      have H := mul_pos hb₀ (show 0 < z-g w by dsimp [z]; linarith)
      exact sub_pos.mp (H.trans_eq high.symm)
    exact Set.disjoint_left.mp (hd n h.distinct) (openTile_of_signed (abs_lt.mpr ⟨ha', hlow⟩) hAi)
      (openTile_of_signed (abs_lt.mpr ⟨hhigh, hb'⟩) hBj)
  have gap (w : ℝ × ℝ) (hw : w ∈ Icc (-r,-r) (r,r)) (z : ℝ) (hz : z ∈ Ioo (f w) (g w)) :
      chart p w z ∈ U := by
    have hz' : |z| < ρ := abs_lt.mpr ⟨(abs_lt.mp (hA' w (inBall hw hrs))).1.trans hz.1,
      hz.2.trans (abs_lt.mp (hB' w (inBall hw hrt))).2⟩
    obtain ⟨hcont, hrest', _⟩ := interiorPoint w hw z hz'
    refine ⟨hcont, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    by_cases hki : k = i
    · subst k
      have he := coord_sub_graph a A p (1 / 2) w z ha₀.ne'
      have hh := mul_pos ha₀ (sub_pos.mpr hz.1)
      have hlt := (abs_le.mp (a.abs_coord A _ ▸ UnitCube.mem_closedTile.mp hk a.axis)).2
      linarith only [he, hh, hlt]
    by_cases hkj : k = j
    · subst k
      have he := coord_sub_graph b B p (-(1 / 2)) w z hb₀.ne'
      have hh := mul_neg_of_pos_of_neg hb₀ (sub_neg.mpr hz.2)
      have hlt := (abs_le.mp (b.abs_coord B _ ▸ UnitCube.mem_closedTile.mp hk b.axis)).1
      exact hlt.not_gt (sub_neg.mp (he.trans_lt hh))
    exact hrest' k hki hkj hk
  have hm : MeasurableSet U := Metric.isOpen_ball.measurableSet.diff
    (isClosed_iUnion_of_finite fun k => (q n k).isClosed_closedTile).measurableSet
  have hf : volume U ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall p R).measure_ne_top
    (measure_mono (sdiff_subset.trans Metric.ball_subset_closedBall))
  obtain ⟨h₁, h₂⟩ := affine_patch_bound p a b A B r hr hm hf ordered gap
  have hzero := ordered 0 (show (0 : ℝ × ℝ) ∈ Icc (-r,-r) (r,r) from
    ⟨⟨by simpa using hr.le, by simpa using hr.le⟩, ⟨hr.le, hr.le⟩⟩)
  refine ⟨sub_nonneg.mpr (by simpa [f,g,SignedAxis.graph] using hzero), h₁, ?_⟩
  have he := mul_le_mul_of_nonneg_left (normal_distance a b A B ha₀ hb₀)
    (show 0 ≤ 4*r^3 by positivity)
  linarith only [he, h₂]

/-- The product of two transverse tilt components on a square of the octant graph
is bounded by the sum of the four face-normal mismatches along its edges. The
bound holds for arbitrary orthogonal frames without choosing Euler angles. -/
theorem octant_tilt_product_le (base alongI alongJ both : Frame) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |⟪base k, alongJ i⟫| * |⟪base k, alongI j⟫| ≤
      ‖base i - alongI i‖ + ‖base j - alongJ j‖ + ‖alongJ i - both i‖ + ‖alongI j - both j‖ := by
  let u := alongJ i
  let v := alongI j
  have hdist (x y z : Space) (hz : ‖z‖ = 1) : |⟪x, z⟫ - ⟪y, z⟫| ≤ ‖x-y‖ := by
    simpa only [inner_sub_left, hz, mul_one] using abs_real_inner_le_norm (x-y) z
  have hai : |⟪base i, v⟫| ≤ ‖base i - alongI i‖ := by
    simpa [v, alongI.inner_eq_zero hij] using hdist (base i) (alongI i) v (alongI.norm_eq_one j)
  have haj : |⟪base j, u⟫| ≤ ‖base j - alongJ j‖ := by
    simpa [u, alongJ.inner_eq_zero hij.symm] using
      hdist (base j) (alongJ j) u (alongJ.norm_eq_one i)
  have hinner : |⟪u,v⟫| ≤ ‖u - both i‖ + ‖v - both j‖ := by
    have h₁ := hdist u (both i) v (alongI.norm_eq_one j)
    have h₂ := hdist v (both j) (both i) (both.norm_eq_one i)
    rw [← real_inner_comm (both i) v] at h₁
    rw [both.inner_eq_zero hij.symm, sub_zero] at h₂
    have htri : |⟪u,v⟫| ≤ |⟪u,v⟫ - ⟪v,both i⟫| + |⟪v,both i⟫| := by
      simpa using abs_sub_le ⟪u,v⟫ ⟪v,both i⟫ (0 : ℝ)
    exact htri.trans (add_le_add h₁ h₂)
  let term (l : Fin 3) := ⟪base l, u⟫ * ⟪base l, v⟫
  have hi : |term i| ≤ ‖base i - alongI i‖ := by
    have h := abs_real_inner_le_norm (base i) u
    rw [base.norm_eq_one, alongJ.norm_eq_one i, one_mul] at h
    exact (abs_mul ..).le.trans ((mul_le_of_le_one_left (abs_nonneg _) h).trans hai)
  have hj : |term j| ≤ ‖base j - alongJ j‖ := by
    have h := abs_real_inner_le_norm (base j) v
    rw [base.norm_eq_one, alongI.norm_eq_one j, one_mul] at h
    exact (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _) h).trans haj)
  have hs : (∑ l, term l) = ⟪u, v⟫ := by
    simpa only [term, real_inner_comm u] using base.sum_inner_mul_inner u v
  have hsplit (t : Fin 3 → ℝ) : ∑ l, t l = t i + t j + t k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring
  have he : term k = ⟪u,v⟫ - (term i + term j) := by rw [← hs, hsplit]; ring
  have htri : |⟪u,v⟫ - (term i + term j)| ≤ |⟪u,v⟫| + |term i + term j| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le ⟪u,v⟫ (0 : ℝ) (term i + term j)
  have h := htri.trans (add_le_add hinner ((abs_add_le ..).trans (add_le_add hi hj)))
  rw [← abs_mul]
  change |term k| ≤ _
  rw [he]
  linarith only [h]

end Junction
end SquarePacking.HypercubePacking
