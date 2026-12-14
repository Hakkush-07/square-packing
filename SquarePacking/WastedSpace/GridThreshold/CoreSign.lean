module

public import SquarePacking.WastedSpace.GridThreshold.FourCorners
public import SquarePacking.WastedSpace.GridThreshold.OverlapSign
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The masked sign when the two slits cover the cores of the projections -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.GridTile

private def closedAxis (ε z : ℝ) : Set ℝ := {t | Int.fract (z + t) = 0 ∨ ε ≤ Int.fract (z + t)}

private theorem axis_meas (ε z : ℝ) : MeasurableSet (closedAxis ε z) := by
  have m := measurable_fract.comp ((measurable_const (a := z)).add measurable_id)
  exact (measurableSet_eq_fun m measurable_const).union (measurableSet_le measurable_const m)

private theorem axis_local {ε z : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 200) {j : ℤ}
    (z₀ : (j : ℝ) ≤ z) (z₁ : z ≤ (j : ℝ) + ε) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    t ∈ closedAxis ε z ↔ (j : ℝ) + ε - z ≤ t ∨ t ≤ -(z - j) := by
  let v := z - (j : ℝ) + t
  have ev : Int.fract (z + t) = Int.fract v := by
    rw [show z + t = v + (j : ℝ) by dsimp [v]; ring, Int.fract_add_intCast]
  change Int.fract (z + t) = 0 ∨ ε ≤ Int.fract (z + t) ↔ _
  rw [ev]
  rw [abs_le] at ht
  by_cases hn : v < 0
  · have floor : ⌊v⌋ = -1 := Int.floor_eq_iff.mpr ⟨by dsimp [v]; push_cast; linarith,
      by push_cast; linarith⟩
    have low : ε ≤ Int.fract v := by
      rw [Int.fract, floor]
      dsimp [v]
      push_cast
      linarith
    exact iff_of_true (Or.inr low) (Or.inr (by dsimp [v] at hn; linarith))
  · have floor : ⌊v⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using le_of_not_gt hn,
      by dsimp [v]; push_cast; linarith⟩
    simp only [Int.fract, floor, Int.cast_zero, sub_zero]
    dsimp [v] at *
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith

private theorem ae_fract_ne_zero (z : ℝ) : ∀ᵐ x : ℝ, Int.fract (z + x) ≠ 0 := by
  filter_upwards [(Set.countable_range (fun j : ℤ => (j : ℝ) - z)).ae_notMem volume] with x hx
  intro hf
  apply hx
  obtain ⟨i, hi⟩ := Int.fract_eq_zero_iff.mp hf
  exact ⟨i, by linarith only [hi]⟩

/-- Five explicit inequalities for the reflection of a retained hole corner,
with the retained coordinates at least 98 percent of the intrinsic half-width. -/
private theorem corner_scales {θ : ℝ} (pos : 0 < θ) (small : θ ≤ 1 / 100) :
    let c := Real.cos θ
    let s := Real.sin θ
    let a := (c + s - 1) / 2
    let b := (1 - c + s) / 2
    let L := (49 / 50) * a
    0 < L ∧ s ≤ c ∧ s / c * (2 * (a - c * L)) ≤ b - a ∧
      c / s * (2 * (a - c * L)) ≤ 1 - b - a ∧
      a * (s + c) + (2 * (a - c * L)) / s + (2 * (a - c * L)) / c ≤ 1 / 2 ∧
      a * (s + c) ≤ 1 / 50 := by
  intro c s a b L
  have sc : 0 < s := Real.sin_pos_of_pos_of_lt_pi pos (by linarith [Real.pi_gt_three])
  have sl : s ≤ 1 / 100 := (Real.sin_le pos.le).trans small
  have cc : 99 / 100 ≤ c := by
    have sq := pow_le_pow_left₀ pos.le small 2
    dsimp [c]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have cp : 0 < c := by linarith
  have c₁ : c ≤ 1 := Real.cos_le_one θ
  have unit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have sum : 1 < c + s := by
    by_contra! h
    nlinarith [mul_nonneg (add_nonneg cp.le sc.le) (sub_nonneg.mpr h), mul_pos cp sc]
  have ap : 0 < a := by dsimp [a]; linarith
  have as' : 2 * a ≤ s := by dsimp [a]; linarith
  let d := 2 * (a - c * L)
  have dsmall : d ≤ s / 10 := by
    have m := mul_le_mul_of_nonneg_right cc ap.le
    dsimp only [d, L]; nlinarith only [m, as', ap]
  have ds : d / s ≤ 1 / 10 := (div_le_iff₀ sc).mpr (by linarith)
  have dc : d / c ≤ 1 / 10 := (div_le_iff₀ cp).mpr (by linarith)
  have width : a * (s + c) ≤ 1 / 50 := by
    nlinarith only [as', sl, mul_le_mul_of_nonneg_left (add_le_add sl c₁) ap.le]
  refine ⟨by dsimp [L]; positivity, by linarith, ?_, ?_, by linarith only [width, ds, dc], width⟩
  · change s / c * d ≤ b - a
    rw [div_mul_eq_mul_div, div_le_iff₀ cp]
    have gap : b - a = 1 - c := by dsimp [a, b]; ring
    rw [gap]
    have cmp : 1 + c ≤ 10 * c := by linarith
    have m := mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr c₁)
    nlinarith only [m, unit, mul_le_mul_of_nonneg_left dsmall sc.le]
  · change c / s * d ≤ 1 - b - a
    rw [div_mul_eq_mul_div, div_le_iff₀ sc]
    have g : 1 - b - a = 1 - s := by dsimp [a, b]; ring
    rw [g]
    nlinarith only [mul_le_mul_of_nonneg_left dsmall cp.le,
      mul_le_mul_of_nonneg_right c₁ sc.le, mul_le_mul_of_nonneg_left sl sc.le, sc.le]

/-- Both slits cover the middle 98 percent of their projected intervals. -/
def slitCoversCores (ε : ℝ) (q : UnitSquare) : Prop :=
  let Q := positiveTile q
  let a := (Real.cos Q.angle + Real.sin Q.angle - 1) / 2
  let z := Q.center - ((1 / 2, 1 / 2) : Point)
  slitCoversPhase ε (49 / 50 * a) z.1 ∧ slitCoversPhase ε (49 / 50 * a) z.2

/-- Each retained corner of the projected hole can be paired with at least
as much retained overlap when both slits cover the cores. -/
theorem gridTest_mass_of_core_coverage (q : UnitSquare) {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t)
    (h₁ : ∀ t, p t ≤ 1) (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (tilt : 0 < q.inclination) (small : q.inclination ≤ 1 / 100) (covers : slitCoversCores ε q) :
    1 ≤ ∫ z in q.closedTile, gridTest ε p z := by
  let Q := positiveTile q
  let θ := Q.angle
  let c := Real.cos θ
  let s := Real.sin θ
  let a := (c + s - 1) / 2
  let b := (1 - c + s) / 2
  let L := 49 / 50 * a
  let z := Q.center - ((1 / 2, 1 / 2) : Point)
  let S := closedAxis ε z.1 ×ˢ closedAxis ε z.2
  let G := gridTest ε p
  let F := fun u : Point => G (z + u)
  let H := closedIntrinsicBox c s (-a) a (-a) a
  let X := closedIntrinsicBox c s a b a (1 - b)
  let Y := closedIntrinsicBox c s a (1 - b) (-b) (-a)
  have θeq : θ = q.inclination := positiveTile_angle q
  have θpos : 0 < θ := θeq ▸ tilt
  have θsmall : θ ≤ 1 / 100 := θeq ▸ small
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi θpos (by linarith [Real.pi_gt_three])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have unit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  obtain ⟨hL, sc, hr, ht, hv, width⟩ := corner_scales θpos θsmall
  change 0 < L at hL
  obtain ⟨⟨i, ix, ix'⟩, ⟨j, jy, jy'⟩⟩ := covers
  change (i : ℝ) + L ≤ z.1 at ix
  change z.1 ≤ i + ε - L at ix'
  change (j : ℝ) + L ≤ z.2 at jy
  change z.2 ≤ j + ε - L at jy'
  have ix₀ : (i : ℝ) ≤ z.1 := by linarith
  have ix₁ : z.1 ≤ i + ε := by linarith
  have jy₀ : (j : ℝ) ≤ z.2 := by linarith
  have jy₁ : z.2 ≤ j + ε := by linarith
  have ms : MeasurableSet S := (axis_meas ..).prod (axis_meas ..)
  have areas : volume (H ∩ S) ≤ volume (X ∩ S) + volume (Y ∩ S) := by
    apply four_corner_area_le (a := a) (b := b) (L := L) (xp := (i : ℝ) + ε - z.1) (xm := z.1 - i)
      (yp := (j : ℝ) + ε - z.2) (ym := z.2 - j) hc hs sc unit
      (by dsimp [a, b]; ring) (by dsimp [a, b]; ring) hL
      ⟨by linarith, by linarith, by linarith, by linarith⟩ hr ht hv (width.trans (by norm_num))
    · intro u hx hy
      exact and_congr (axis_local he hes ix₀ ix₁ u.1 hx) (axis_local he hes jy₀ jy₁ u.2 hy)
    · intro i j u
      simp [S, closedAxis, ← add_assoc, Int.fract_add_intCast]
  have aeCoord : ∀ᵐ u : Point, Int.fract (z.1 + u.1) ≠ 0 ∧ Int.fract (z.2 + u.2) ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_fract_ne_zero z.1)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_fract_ne_zero z.2))
  let N := 1 + 200 * ε * retainedMean ε p
  let k := ((1 - ε)⁻¹ * (1 - ε)⁻¹) / N
  have mp : 0 ≤ retainedMean ε p := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    apply mul_nonneg _ (h₀ x)
    unfold retainedWeight
    split
    · exact inv_nonneg.mpr (by linarith)
    · rfl
  have nN : 0 < N := by dsimp [N]; positivity
  have nk : 0 ≤ k := div_nonneg (by rw [← sq]; positivity) nN.le
  let f := fun u : Point => 1 + 100 * ε * (p (z.1 + u.1) + p (z.2 + u.2))
  have base (u : Point) : 1 ≤ f u := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (add_nonneg (h₀ _) (h₀ _)))
  have aeF : F =ᵐ[volume] S.indicator (fun u => k * f u) := by
    filter_upwards [aeCoord] with u hu
    have mem : u ∈ S ↔ ε ≤ Int.fract (z.1 + u.1) ∧ ε ≤ Int.fract (z.2 + u.2) := by
      simp [S, closedAxis, hu.1, hu.2]
    by_cases hx : ε ≤ Int.fract (z.1 + u.1) <;> by_cases hy : ε ≤ Int.fract (z.2 + u.2)
    · rw [indicator_of_mem (mem.mpr ⟨hx, hy⟩)]
      dsimp [F, G, gridTest, extraSquareTest, retainedWeight, f, k, N]
      simp only [hx, hy, ite_true]
      ring
    all_goals
      rw [indicator_of_notMem (fun m => by obtain ⟨hx', hy'⟩ := mem.mp m; contradiction)]
      simp [F, G, gridTest, extraSquareTest, retainedWeight, hx, hy]
  have pk (u : Point) (hu : u ∈ H) : f u = 1 := by
    obtain ⟨hx, hy⟩ := abs_mem_closedHole hc hs unit hu
    have wx : |u.1| ≤ 1 / 50 := hx.trans width
    have wy : |u.2| ≤ 1 / 50 := hy.trans width
    have x : p (z.1 + u.1) = 0 := zeroNear i _ (abs_le.mpr
      ⟨by linarith [(abs_le.mp wx).1], by linarith [(abs_le.mp wx).2]⟩)
    have y : p (z.2 + u.2) = 0 := zeroNear j _ (abs_le.mpr
      ⟨by linarith [(abs_le.mp wy).1], by linarith [(abs_le.mp wy).2]⟩)
    simp [f, x, y]
  have cf : Continuous f := by dsimp [f]; fun_prop
  have fi {A : Set Point} (fa : volume A ≠ ⊤) : IntegrableOn (fun u => k * f u) A := by
    apply IntegrableOn.of_bound fa.lt_top ((continuous_const.mul cf).aestronglyMeasurable)
      (k * (1 + 100 * ε * 2))
    apply ae_of_all
    intro u
    change ‖k * f u‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg nk (zero_le_one.trans (base u)))]
    apply mul_le_mul_of_nonneg_left _ nk
    have hh := add_le_add (h₁ (z.1 + u.1)) (h₁ (z.2 + u.2))
    dsimp only [f]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 100 * ε)]
  have finite (v w l t : ℝ) : volume (closedIntrinsicBox c s v w l t) ≠ ⊤ := by
    rw [← measure_congr (intrinsicBox_ae_eq_closed θ v w l t), intrinsicBox,
      (UnitSquare.mk 0 θ).measurePreserving_coord.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    finiteness
  have holeId : (∫ u in H, F u) = volume.real (H ∩ S) * k := by
    rw [integral_congr_ae (ae_restrict_of_ae aeF), setIntegral_indicator ms]
    rw [setIntegral_congr_fun ((closedIntrinsicBox_meas ..).inter ms)
      (g := fun _ => k) (fun u hu => by rw [pk u hu.1, mul_one]), setIntegral_const, smul_eq_mul]
  have cost (T : Set Point) (fin : volume T ≠ ⊤) :
      volume.real (T ∩ S) * k ≤ ∫ u in T, F u := by
    rw [integral_congr_ae (ae_restrict_of_ae aeF), setIntegral_indicator ms,
      ← smul_eq_mul, ← setIntegral_const]
    have finite := measure_ne_top_of_subset (inter_subset_left (s := T) (t := S)) fin
    exact integral_mono (integrableOn_const finite) (fi finite) fun u =>
      le_mul_of_one_le_right nk (base u)
  obtain ⟨mG, bG⟩ := gridTest_pointwise he.le hes hp h₀ h₁
  have pp (u : ℝ) (i : ℤ) : p (u + i) = p u := by simpa using per.zsmul i u
  have disc := periodic_tile_dissection_at Q hc.le hs.le (f := G) mG
    (fun i j u => by simp only [G, gridTest, extraSquareTest, retainedWeight,
      Int.fract_add_intCast, pp]) (fun u => (bG u).1) (fun u => (bG u).2.1)
  have swap (u : Point) : G u.swap = G u := by dsimp [G, gridTest, extraSquareTest]; ring
  rw [integral_positiveTile q swap, gridTest_cell_mass he.le hes hp per h₀ h₁] at disc
  change (∫ u in q.closedTile, G u) - 1 =
    (∫ u in intrinsicBox θ a b a (1 - b), F u) + (∫ u in intrinsicBox θ a (1 - b) (-b) (-a), F u) -
      ∫ u in intrinsicBox θ (-a) a (-a) a, F u at disc
  simp_rw [setIntegral_congr_set (intrinsicBox_ae_eq_closed θ _ _ _ _)] at disc
  change _ = (∫ u in X, F u) + (∫ u in Y, F u) - ∫ u in H, F u at disc
  rw [holeId] at disc
  have xfin := measure_ne_top_of_subset (inter_subset_left (s := X) (t := S))
    (finite a b a (1 - b))
  have yfin := measure_ne_top_of_subset (inter_subset_left (s := Y) (t := S))
    (finite a (1 - b) (-b) (-a))
  have bound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨xfin, yfin⟩) areas
  rw [ENNReal.toReal_add xfin yfin] at bound
  change volume.real (H ∩ S) ≤ volume.real (X ∩ S) + volume.real (Y ∩ S) at bound
  change 1 ≤ ∫ u in q.closedTile, G u
  nlinarith only [disc, mul_le_mul_of_nonneg_right bound nk,
    cost X (finite a b a (1 - b)), cost Y (finite a (1 - b) (-b) (-a))]

end SquarePacking.WastedSpace.GridTile
