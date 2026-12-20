module

public import SquarePacking.WastedSpace.GridThreshold.SlitSections
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Retention at the edges of the slits

A near-zero raw deficit forces the two short projections either to lose little
overlap or to be almost entirely covered by the slits. The latter alternative
allows the four-corner comparison.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.GridTile

private theorem retainedHole_le (θ : ℝ) (z : Point) (ε : ℝ) (hc : 0 < Real.cos θ)
    (hs : 0 < Real.sin θ) :
    let c := Real.cos θ
    let s := Real.sin θ
    let a := (c + s - 1) / 2
    let U := volume.real (Icc (-a) a ∩ shiftedSlit ε z.1)
    let V := volume.real (Icc (-a) a ∩ shiftedSlit ε z.2)
    let S := (fun u : Point => z + u) ⁻¹' AboveInt.slitSet ε
    volume.real (intrinsicBox θ (-a) a (-a) a \ S) ≤
      (2 * a - U + 4 * a ^ 2) * (2 * a - V + 4 * a ^ 2) := by
  intro c s a U V S
  have unit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have ap : 0 ≤ a := by
    by_contra! neg
    have h : c + s < 1 := by dsimp [a] at neg; linarith
    nlinarith only [unit, h, mul_nonneg hc.le hs.le,
      mul_nonneg (add_nonneg hc.le hs.le) (sub_nonneg.mpr h.le)]
  let w := a * (s + c)
  let I := Icc (-w) w
  have width : w = a + 2 * a ^ 2 := by dsimp [w, a]; ring
  have aw : a ≤ w := by rw [width]; nlinarith [sq_nonneg a]
  let D := fun t => I \ shiftedSlit ε t
  have fin (v : ℝ) : volume (D v) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (by simp [I])
  have bound (v : ℝ) : volume.real (D v) ≤
      2 * a - volume.real (Icc (-a) a ∩ shiftedSlit ε v) + 4 * a ^ 2 := by
    have id := measureReal_sdiff_add_inter (μ := volume) (s := I)
      (measurable_shiftedSlit ε v) (by simp [I])
    have sub : Icc (-a) a ∩ shiftedSlit ε v ⊆ I ∩ shiftedSlit ε v :=
      inter_subset_inter_left _ (Icc_subset_Icc (neg_le_neg aw) aw)
    have cmp := measureReal_mono (μ := volume) sub
      (measure_ne_top_of_subset inter_subset_left (by simp [I]))
    change volume.real (D v) + _ = volume.real (Icc (-w) w) at id
    rw [Real.volume_real_Icc_of_le (by linarith)] at id
    linarith only [id, cmp, width]
  have sub : intrinsicBox θ (-a) a (-a) a \ S ⊆ D z.1 ×ˢ D z.2 := by
    rintro p ⟨h, out⟩
    obtain ⟨x, y⟩ := abs_mem_closedHole hc hs unit (intrinsicBox_subset_closed θ _ _ _ _ h)
    exact ⟨⟨abs_le.mp x, fun hx => out (Or.inl hx)⟩, ⟨abs_le.mp y, fun hy => out (Or.inr hy)⟩⟩
  have prod : volume (D z.1 ×ˢ D z.2) = volume (D z.1) * volume (D z.2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  apply (measureReal_mono (μ := volume) sub (by
    rw [prod]; exact ENNReal.mul_ne_top (fin _) (fin _))).trans
  rw [measureReal_def, prod, ENNReal.toReal_mul]
  exact mul_le_mul (bound z.1) (bound z.2) ENNReal.toReal_nonneg
    (ENNReal.toReal_nonneg.trans (bound z.1))

theorem raw_dissection (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200)
    (tilt : 0 < q.inclination) :
    let Q := positiveTile q
    let c := Real.cos Q.angle
    let s := Real.sin Q.angle
    let a := (c + s - 1) / 2
    let z := Q.center - ((1 / 2, 1 / 2) : Point)
    let S := (fun u : Point => z + u) ⁻¹' AboveInt.slitSet ε
    (1 - ε) ^ 2 * (1 - ∫ u in q.closedTile, extraSquareTest ε u) =
      volume.real (intrinsicBox Q.angle (-a) a (-a) a \ S) - 4 * a ^ 2 + slitOverlapLoss ε q := by
  intro Q c s a z S
  let θ := Q.angle
  let b := (1 - c + s) / 2
  let X := intrinsicBox θ a b a (1 - b)
  let Y := intrinsicBox θ a (1 - b) (-b) (-a)
  let H := intrinsicBox θ (-a) a (-a) a
  let R := extraSquareTest ε
  have th : θ = q.inclination := positiveTile_angle q
  have hth : 0 < θ := th ▸ tilt
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [q.inclination_le, Real.pi_pos], by linarith [q.inclination_le, Real.pi_pos]⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hth (by linarith [q.inclination_le, Real.pi_pos])
  have mS : MeasurableSet S := ((measurable_shiftedSlit ε z.1).preimage measurable_fst).union
    ((measurable_shiftedSlit ε z.2).preimage measurable_snd)
  have cell : (∫ u in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, R u) = 1 := by
    simpa [R, gridTest, retainedMean] using gridTest_cell_mass he hes
      (p := fun _ => (0 : ℝ)) continuous_const (fun _ => rfl) (fun _ => le_rfl)
      (fun _ => zero_le_one)
  have mr : Measurable (retainedWeight ε) :=
    measurable_const.ite (measurableSet_le measurable_const measurable_fract) measurable_const
  have mR : Measurable R := (mr.comp measurable_fst).mul (mr.comp measurable_snd)
  have hb : 0 < 1 - ε := by linarith
  have disc := periodic_tile_dissection_at Q hc.le hs.le mR
    (fun i j p => by simp [R, extraSquareTest, retainedWeight])
    (AboveInt.extraSquareTest_nonneg (by linarith))
    (M := (1 - ε)⁻¹ * (1 - ε)⁻¹) (fun p => by
      dsimp [R, extraSquareTest, retainedWeight]; split_ifs <;> simp [mul_self_nonneg])
  have swap (p : Point) : R p.swap = R p := mul_comm ..
  rw [integral_positiveTile q swap, cell] at disc
  change (∫ u in q.closedTile, R u) - 1 =
    (∫ u in X, R (z + u)) + (∫ u in Y, R (z + u)) - ∫ u in H, R (z + u) at disc
  have scaled (A : Set Point) : (1 - ε) ^ 2 * (∫ u in A, R (z + u)) = volume.real (A \ S) := by
    have eqn (u : Point) : R (z + u) = Sᶜ.indicator (fun _ => (1 - ε)⁻¹ * (1 - ε)⁻¹) u := by
      by_cases hx : ε ≤ Int.fract (z.1 + u.1) <;> by_cases hy : ε ≤ Int.fract (z.2 + u.2) <;>
        simp [R, extraSquareTest, retainedWeight, S, AboveInt.slitSet, not_lt, hx, hy,
          Set.indicator]
    simp_rw [eqn]
    rw [setIntegral_indicator mS.compl, setIntegral_const, smul_eq_mul]
    change _ = volume.real (A ∩ Sᶜ)
    field_simp
  have ab : a ≤ b := by dsimp [a, b]; linarith [Real.cos_le_one θ]
  have ac : a ≤ 1 - b := by dsimp [a, b]; linarith [Real.sin_le_one θ]
  have unit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have area : volume.real X + volume.real Y = 4 * a ^ 2 := by
    rw [show X = intrinsicBox θ a b a (1 - b) from rfl, intrinsicBox_area _ _ _ _ _ ab ac,
      show Y = intrinsicBox θ a (1 - b) (-b) (-a) from rfl,
      intrinsicBox_area _ _ _ _ _ ac (neg_le_neg ab)]
    dsimp [a, b]
    nlinarith only [unit]
  have x := measureReal_sdiff_add_inter (μ := volume) (s := X) mS
    (intrinsicBox_finite θ a b a (1 - b))
  have y := measureReal_sdiff_add_inter (μ := volume) (s := Y) mS
    (intrinsicBox_finite θ a (1 - b) (-b) (-a))
  have d := congrArg (fun v : ℝ => (1 - ε) ^ 2 * v) disc
  rw [mul_sub, mul_sub, mul_add, scaled X, scaled Y, scaled H] at d
  change _ = volume.real (H \ S) - 4 * a ^ 2 + (volume.real (X ∩ S) + volume.real (Y ∩ S))
  change (1 - ε) ^ 2 * (1 - ∫ u in q.closedTile, R u) = _
  nlinarith only [d, x, y, area]

/-- A fixed small range suffices for the qualitative sign and the asymptotic result. -/
def retentionThreshold : ℝ := 1 / 1000000000000

private theorem scales {θ : ℝ} (pos : 0 < θ) (small : θ ≤ retentionThreshold) :
    let c := Real.cos θ
    let s := Real.sin θ
    let a := (c + s - 1) / 2
    0 < a ∧ 2 * a ≤ θ ∧ θ ≤ 6 * a ∧
      (1 - c) / s ≤ a + 20 * a ^ 2 ∧ (1 - c) / c ≤ 20 * a ^ 2 := by
  intro c s a
  have sm : θ ≤ 1 / 100 := small.trans (by norm_num [retentionThreshold])
  have cs : 99 / 100 ≤ c := by
    have sq := pow_le_pow_left₀ pos.le sm 2
    dsimp [c]; linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hc : 0 < c := by linarith
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi pos (by linarith [Real.pi_gt_three])
  have cc : c ≤ 1 := Real.cos_le_one θ
  have st : s ≤ θ := Real.sin_le pos.le
  have unit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have loss : 1 - c ≤ s ^ 2 := by nlinarith only [unit, mul_nonneg hc.le (sub_nonneg.mpr cc)]
  have sl : s ≤ 1 / 100 := st.trans sm
  have sa : s ≤ 3 * a := by
    dsimp [a]
    nlinarith only [loss, mul_le_mul_of_nonneg_right sl hs.le, hs.le]
  have ap : 0 < a := by linarith
  have tc := Real.le_tan pos.le (by linarith [Real.pi_gt_three])
  rw [Real.tan_eq_sin_div_cos] at tc
  have tc' : θ * c ≤ s := (le_div_iff₀ hc).mp tc
  have loss' : 1 - c ≤ 9 * a ^ 2 := by nlinarith only [loss, pow_le_pow_left₀ hs.le sa 2]
  let g := (1 - c) / s
  have gp : 0 ≤ g := div_nonneg (sub_nonneg.mpr cc) hs.le
  have id : g * (1 + c) = s := by
    dsimp [g]
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
    nlinarith only [unit]
  have gs : g ≤ s := by nlinarith only [id, mul_nonneg gp hc.le]
  have gap : 2 * (g - a) = (1 - c) * (1 + g) := by dsimp [a]; linarith only [id]
  refine ⟨ap, by dsimp [a]; linarith, ?_, ?_, ?_⟩
  · nlinarith only [tc', mul_le_mul_of_nonneg_left cs pos.le, sa, ap.le]
  · change g ≤ _
    have gsmall : 1 + g ≤ 2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left gsmall (sub_nonneg.mpr cc), gap, loss', sq_nonneg a]
  · apply (div_le_iff₀ hc).mpr
    nlinarith only [loss', mul_le_mul_of_nonneg_right cs (sq_nonneg a), sq_nonneg a]

/-- Away from small overlap loss the normalized section lengths are forced
to the full-coverage end of the interval. -/
private theorem lengths_of_deficit {a ε θ U V g b loss d : ℝ} (ap : 0 < a)
    (asize : a ≤ retentionThreshold) (he : 0 < ε) (esize : ε ≤ retentionThreshold)
    (alo : 2 * a ≤ θ) (ahi : θ ≤ 6 * a)
    (u₀ : 0 ≤ U) (u₁ : U ≤ 2 * a) (v₀ : 0 ≤ V) (v₁ : V ≤ 2 * a)
    (gsize : g ≤ a + 20 * a ^ 2) (bsize : b ≤ 20 * a ^ 2)
    (removed : loss ≤ g * (U + V) + 2 * b * ε) (large : θ ^ 2 / 80 < loss)
    (raw : -(900 * ε * θ ^ 2) < d)
    (hole : d ≤ (2 * a - U + 4 * a ^ 2) * (2 * a - V + 4 * a ^ 2) - 4 * a ^ 2 + loss) :
    a + 49 / 50 * a ≤ U ∧ a + 49 / 50 * a ≤ V := by
  have a₂ := sq_nonneg a
  have cube := mul_le_mul_of_nonneg_right asize a₂
  have esq := mul_le_mul_of_nonneg_right esize a₂
  have am : 20 * a ^ 2 ≤ a := by
    have m := mul_le_mul_of_nonneg_right asize ap.le
    unfold retentionThreshold at m
    nlinarith only [m, ap.le]
  have low := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * a) alo 2
  have high := pow_le_pow_left₀ ((by positivity : 0 ≤ 2 * a).trans alo) ahi 2
  have rb := mul_le_mul_of_nonneg_right bsize he.le
  have rg := mul_le_mul_of_nonneg_right gsize (add_nonneg u₀ v₀)
  have sum' : a / 100 ≤ U + V := by
    by_contra! h
    have gm := mul_le_mul_of_nonneg_right (show g ≤ 2 * a by linarith only [am, gsize])
      (add_nonneg u₀ v₀)
    have bad := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 2 * a)
    unfold retentionThreshold at esq
    nlinarith only [large, low, gm, bad, rb, esq, removed, a₂]
  have uh := mul_le_mul_of_nonneg_right (add_le_add u₁ v₁) a₂
  have qpow := mul_le_mul_of_nonneg_right (show a ^ 2 ≤ a by linarith only [am, a₂]) a₂
  have eθ := mul_le_mul_of_nonneg_left high he.le
  have cost : a * (U + V) - U * V ≤ a ^ 2 / 1000000 := by
    unfold retentionThreshold at cube esq
    nlinarith only [hole, raw, removed, rb, rg, uh, qpow,
      mul_nonneg (add_nonneg u₀ v₀) a₂, eθ, cube, esq, a₂]
  have force {u v : ℝ} (u1 : u ≤ 2 * a) (v0 : 0 ≤ v) (v1 : v ≤ 2 * a)
      (gap : a * (u + v) - u * v ≤ a ^ 2 / 1000000) (uBig : a / 200 ≤ u) : a + 49 / 50 * a ≤ v := by
    apply le_of_mul_le_mul_left (a := a) _ ap
    nlinarith only [mul_le_mul_of_nonneg_right uBig (sub_nonneg.mpr v1),
      mul_nonneg v0 (sub_nonneg.mpr u1), gap, a₂]
  have reverse : a * (V + U) - V * U ≤ a ^ 2 / 1000000 := by linarith only [cost]
  by_cases big : a / 200 ≤ U
  · have v := force u₁ v₀ v₁ cost big
    exact ⟨force v₁ u₀ u₁ reverse (by linarith), v⟩
  · have u := force v₁ u₀ u₁ reverse (by linarith)
    exact ⟨u, force u₁ v₀ v₁ cost (by linarith)⟩

/-- If the raw weight incurs no sufficiently large surplus and the overlaps
lose appreciable area, both slits contain their symmetric cores. -/
theorem slitCoversCores_of_small_surplus (q : UnitSquare) {ε : ℝ} (he : 0 < ε)
    (hes : ε ≤ retentionThreshold) (tilt : 0 < q.inclination)
    (small : q.inclination ≤ retentionThreshold)
    (loss : q.inclination ^ 2 / 80 < slitOverlapLoss ε q)
    (raw : -(900 * ε * q.inclination ^ 2) < 1 - ∫ p in q.closedTile, extraSquareTest ε p) :
    slitCoversCores ε q := by
  let Q := positiveTile q
  let θ := Q.angle
  let c := Real.cos θ
  let s := Real.sin θ
  let a := (c + s - 1) / 2
  let z := Q.center - ((1 / 2, 1 / 2) : Point)
  let S := (fun u : Point => z + u) ⁻¹' AboveInt.slitSet ε
  let len := fun t => volume.real (Icc (-a) a ∩ shiftedSlit ε t)
  have th : θ = q.inclination := positiveTile_angle q
  have θpos : 0 < θ := th ▸ tilt
  have θsm : θ ≤ retentionThreshold := th ▸ small
  have es : ε ≤ 1 / 200 := hes.trans (by norm_num [retentionThreshold])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [q.inclination_le, Real.pi_pos], by linarith [q.inclination_le, Real.pi_pos]⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi θpos (by linarith [q.inclination_le, Real.pi_pos])
  obtain ⟨ap, alo, ahi, gs, bs⟩ := scales θpos θsm
  change 0 < a at ap
  change 2 * a ≤ θ at alo
  change θ ≤ 6 * a at ahi
  have asize : a ≤ retentionThreshold := by linarith
  have u₁ (t : ℝ) : len t ≤ 2 * a := by
    have b := measureReal_mono (μ := volume)
      (inter_subset_left (s := Icc (-a) a) (t := shiftedSlit ε t)) (by simp)
    rw [Real.volume_real_Icc_of_le (by linarith)] at b
    change volume.real _ ≤ _
    linarith
  let d := (1 - ε) ^ 2 * (1 - ∫ p in q.closedTile, extraSquareTest ε p)
  have hb : 0 < 1 - ε := by linarith
  have hb' : (1 - ε) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hb.le (show 1 - ε ≤ 1 by linarith) 2
  have raw' : -(900 * ε * θ ^ 2) < d := by
    rw [← th] at raw
    have m := mul_lt_mul_of_pos_left raw (sq_pos_of_pos hb)
    have n := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 900 * ε * θ ^ 2 by positivity)
    dsimp [d]; nlinarith only [m, n]
  have eqn := raw_dissection q he.le es tilt
  change d = volume.real (intrinsicBox θ (-a) a (-a) a \ S) - 4 * a ^ 2 + slitOverlapLoss ε q at eqn
  have hole := retainedHole_le θ z ε hc hs
  change volume.real (intrinsicBox θ (-a) a (-a) a \ S) ≤
    (2 * a - len z.1 + 4 * a ^ 2) * (2 * a - len z.2 + 4 * a ^ 2) at hole
  rw [← th] at loss
  obtain ⟨x, y⟩ := lengths_of_deficit ap asize he hes alo ahi
    (U := len z.1) (V := len z.2) ENNReal.toReal_nonneg (u₁ _) ENNReal.toReal_nonneg (u₁ _)
    gs bs (slitOverlapLoss_le_sections q he.le (by linarith) tilt) loss raw'
    (by linarith only [hole, eqn])
  have gap : 2 * a + ε < 1 := by unfold retentionThreshold at asize hes; linarith
  change slitCoversPhase ε (49 / 50 * a) z.1 ∧ slitCoversPhase ε (49 / 50 * a) z.2
  exact ⟨slitCoversPhase_of_length gap (show 0 < len z.1 by linarith) x,
    slitCoversPhase_of_length gap (show 0 < len z.2 by linarith) y⟩

/-- The weaker threshold used in the original nonnegative-mass proof. -/
theorem slitCoversCores_of_deficit (q : UnitSquare) {ε : ℝ} (he : 0 < ε)
    (hes : ε ≤ retentionThreshold) (tilt : 0 < q.inclination)
    (small : q.inclination ≤ retentionThreshold)
    (loss : q.inclination ^ 2 / 80 < slitOverlapLoss ε q)
    (raw : -(800 * ε * q.inclination ^ 2) < 1 - ∫ p in q.closedTile, extraSquareTest ε p) :
    slitCoversCores ε q := by
  apply slitCoversCores_of_small_surplus q he hes tilt small loss
  linarith only [raw, mul_nonneg he.le (sq_nonneg q.inclination)]

end SquarePacking.WastedSpace.GridTile
