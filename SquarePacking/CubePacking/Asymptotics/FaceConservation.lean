module

public import SquarePacking.CubePacking.Asymptotics.FaceContact

/-! # Linear control of weak flux at a regular face contact

There are two tiles on a small ball about the limiting contact. The tangential
part of their flux difference integrates to zero. Its normal part is controlled
by face matching, and the remaining integral over the gap is bounded by its
volume. The constants work for all normalized weights and tests. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

namespace SquarePacking.HypercubePacking.Junction

private theorem norm_ofLp_le (v : Space) : ‖v.ofLp‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => PiLp.norm_apply_le v j

private theorem flux_norm_le {ψ : Space → ℝ} (bound : ∀ v, ‖v‖ = 1 → |ψ v| ≤ 1)
    (q : UnitCube 3) : ‖q.faceFlux ψ‖ ≤ 2 := by
  have h (j : Fin 3) : (ψ (q.faceNormal j)) ^ 2 ≤ 1 := by
    have hb := bound (q.faceNormal j) (by simp [UnitCube.faceNormal])
    nlinarith only [sq_abs (ψ (q.faceNormal j)), abs_nonneg (ψ (q.faceNormal j)), hb]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [UnitCube.faceFlux, q.orientation.norm_map]
  have he := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (fun j => ψ (q.faceNormal j)))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    mul_one] at hs
  nlinarith only [he, hs]

private theorem signed_trace (a : SignedAxis) (q : UnitCube 3) {ψ : Space → ℝ}
    (odd : Function.Odd ψ) : ⟪q.faceFlux ψ, a.normal q⟫ = ψ (a.normal q) := by
  cases h : a.positive
  · simpa [SignedAxis.normal, SignedAxis.sign, h] using q.faceFlux_neg_normal_trace odd a.axis
  · simpa [SignedAxis.normal, SignedAxis.sign, h] using q.faceFlux_normal_trace ψ a.axis

private theorem normal_jump (a b : SignedAxis) (A B : UnitCube 3) {ψ : Space → ℝ}
    (odd : Function.Odd ψ) (lip : LipschitzOnWith 1 ψ (Metric.sphere 0 1))
    (bound : ∀ v, ‖v‖ = 1 → |ψ v| ≤ 1) :
    |⟪A.faceFlux ψ - B.faceFlux ψ, a.normal A⟫| ≤ 3 * ‖a.normal A - b.normal B‖ := by
  let u := a.normal A
  let v := b.normal B
  have hu : u ∈ Metric.sphere 0 1 := by simp [u]
  have hv : v ∈ Metric.sphere 0 1 := by simp [v]
  have hl : |ψ u - ψ v| ≤ ‖u-v‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
      lip.dist_le_mul _ hu _ hv
  have he : ⟪A.faceFlux ψ - B.faceFlux ψ, u⟫ =
      (ψ u - ψ v) + ⟪B.faceFlux ψ, v-u⟫ := by
    rw [inner_sub_left, inner_sub_right, signed_trace a A odd, signed_trace b B odd]
    ring
  rw [show a.normal A = u from rfl, he]
  have hn := (abs_real_inner_le_norm (B.faceFlux ψ) (v-u)).trans
    (mul_le_mul_of_nonneg_right (flux_norm_le bound B) (norm_nonneg _))
  rw [norm_sub_rev v u] at hn
  exact (abs_add_le ..).trans (by linarith only [hl, hn])

theorem SignedAxis.coord_step (a : SignedAxis) (q : UnitCube 3) (y : Point 3) (v : Space) (t : ℝ) :
    a.coord q (y + t • v.ofLp) = a.coord q y + t * ⟪a.normal q, v⟫ := by
  have he := q.orientation.inner_map_map (EuclideanSpace.single a.axis (1 : ℝ))
    (q.orientation.symm v)
  rw [q.orientation.apply_symm_apply, EuclideanSpace.inner_single_left] at he
  simp only [SignedAxis.coord, q.coord_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    SignedAxis.normal, real_inner_smul_left]
  rw [show ⟪q.faceNormal a.axis, v⟫ = q.orientation.symm v a.axis from by
    simpa [UnitCube.faceNormal] using he]
  change _ * (_ + t * q.orientation.symm v a.axis) = _
  ring

private theorem lower_mem_iff {ι : Type*} {q : ι → UnitCube 3} {i j : ι} {a b : SignedAxis}
    {y : Point 3} (h : faceNeighborhood q i j a b y) :
    y ∈ (q i).openTile ↔ a.coord (q i) y < 1 / 2 := by
  refine ⟨fun hy => (abs_lt.mp ?_).2, fun hy => openTile_of_signed (abs_lt.mpr ⟨h.2.2.2.1, hy⟩)
    h.2.1⟩
  rw [a.abs_coord]
  exact UnitCube.mem_openTile.mp hy _

private theorem tangent_integral {ι : Type*} {q : ι → UnitCube 3} {i j : ι} {a b : SignedAxis}
    {D : Set (Point 3)} (hD : IsOpen D) (patch : ∀ y ∈ D, faceNeighborhood q i j a b y)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ)
    (supp : tsupport χ ⊆ D) (v : Space) (tangent : ⟪a.normal (q i), v⟫ = 0) :
    (∫ y in (q i).openTile, fderiv ℝ χ y v.ofLp) = 0 := by
  apply integral_direction_eq_zero_of_invariant (q i).isOpen_openTile.measurableSet smooth compact
  intro y hy
  have hc : Continuous (fun t : ℝ => y + t • v.ofLp) := by fun_prop
  have ht : Tendsto (fun t : ℝ => y + t • v.ofLp) (𝓝 0) (𝓝 y) := by simpa using hc.tendsto 0
  filter_upwards [ht (hD.mem_nhds (supp hy))] with t hm
  rw [lower_mem_iff (patch _ hm), lower_mem_iff (patch _ (supp hy)), SignedAxis.coord_step, tangent,
    mul_zero, add_zero]

private theorem flux_estimate_on_patch {ι : Type*} [Fintype ι] (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) {i j : ι}
    {a b : SignedAxis} {D V : Set (Point 3)} (hD : IsOpen D) (hV : MeasurableSet V)
    (hfin : volume V ≠ ⊤) (patch : ∀ y ∈ D, y ∈ V ∧ faceNeighborhood q i j a b y)
    {ψ : Space → ℝ} (bound : ∀ v, ‖v‖ = 1 → |ψ v| ≤ 1)
    {χ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 χ) (compact : HasCompactSupport χ)
    (supp : tsupport χ ⊆ D) (grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ 1) :
    |testFlux q ψ χ| ≤ |⟪(q i).faceFlux ψ - (q j).faceFlux ψ, a.normal (q i)⟫| +
      2 * volume.real (V \ ⋃ k, (q k).closedTile) := by
  classical
  let F (k : ι) := (q k).faceFlux ψ
  let u := a.normal (q i)
  let J := ⟪F i - F j, u⟫
  let T := F i - F j - J • u
  let S := (q i).openTile
  let U := V \ ⋃ k, (q k).closedTile
  let d (v : Space) (y : Point 3) := fderiv ℝ χ y v.ofLp
  let f (y : Point 3) := ∑ k, (q k).openTile.indicator (d (F k)) y
  let err := f - d (F j) - S.indicator (d T)
  have hInt (v : Space) : Integrable (d v) := integrable_direction smooth compact _
  have hS : MeasurableSet S := (q i).isOpen_openTile.measurableSet
  have hU : MeasurableSet U := hV.diff (isClosed_iUnion_of_finite
    (fun k => (q k).isClosed_closedTile)).measurableSet
  have hUf : volume U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have hf (k : ι) := (hInt (F k)).indicator (q k).isOpen_openTile.measurableSet
  have hh : (∫ y, err y) = testFlux q ψ χ := by
    have ht : ⟪u, T⟫ = 0 := by
      have hu : ⟪u, u⟫ = 1 := inner_self_eq_one_of_norm_eq_one (a.norm_normal (q i))
      dsimp only [T]
      rw [inner_sub_right, real_inner_smul_right, hu, mul_one]
      exact sub_eq_zero.mpr (real_inner_comm _ _).symm
    have htan := tangent_integral hD (fun y hy => (patch y hy).2) smooth compact supp T ht
    have hconst := integral_direction_eq_zero_of_invariant (S := Set.univ) MeasurableSet.univ
      smooth compact (F j).ofLp (fun _ _ => Eventually.of_forall (fun _ => Iff.rfl))
    simp only [setIntegral_univ] at hconst
    have hfInt : Integrable f := integrable_finsetSum _ (fun k _ => hf k)
    change (∫ y, (f y - d (F j) y) - S.indicator (d T) y) = _
    have he := integral_sub (hfInt.sub (hInt (F j))) ((hInt T).indicator hS)
    simp only [Pi.sub_apply] at he
    rw [he, integral_sub hfInt (hInt (F j)), integral_indicator hS]
    change ((∫ y, f y) - _) - (∫ y in (q i).openTile, fderiv ℝ χ y T.ofLp) = _
    rw [htan, sub_zero, show (∫ y, d (F j) y) = 0 from hconst, sub_zero]
    dsimp only [f]
    rw [integral_finsetSum _ (fun k _ => hf k)]
    exact Finset.sum_congr rfl fun k _ => integral_indicator (q k).isOpen_openTile.measurableSet
  have hnorm (v : Space) (y : Point 3) : |d v y| ≤ ‖v‖ := by
    exact ((fderiv ℝ χ y).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (grad y)
      (norm_nonneg v.ofLp)).trans (by simpa using norm_ofLp_le v))
  have hown (k : ι) {y : Point 3} (hy : y ∈ (q k).openTile) : f y = d (F k) y := by
    dsimp only [f]
    rw [Finset.sum_eq_single k, indicator_of_mem hy]
    · intro l _ hl
      exact indicator_of_notMem (fun h => Set.disjoint_left.mp (hd hl) h hy) _
    · simp
  let m (y : Point 3) := S.indicator (fun _ => |J|) y + U.indicator (fun _ => (2 : ℝ)) y
  have hm : Integrable m := ((integrable_indicator_iff hS).mpr
    (integrableOn_const (by simp [S]))).add
    ((integrable_indicator_iff hU).mpr (integrableOn_const hUf))
  have hnn (y) : 0 ≤ m y := add_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)
    (indicator_nonneg (fun _ _ => by norm_num) _)
  have hpoint : ∀ᵐ y ∂volume, ‖err y‖ ≤ m y := by
    filter_upwards [eventually_all.mpr (fun k => closedTile_ae_eq_openTile (q k))] with y hy
    by_cases hs : y ∈ tsupport χ
    · obtain ⟨hv, hp⟩ := patch y (supp hs)
      by_cases hi : y ∈ S
      · have hz : err y = J * d u y := by
          have h := hown i hi
          simp only [err, Pi.sub_apply, h, indicator_of_mem hi, d, T, WithLp.ofLp_sub,
            WithLp.ofLp_smul, map_sub, map_smul, smul_eq_mul]
          ring
        have hmaj : |J| ≤ m y := by
          dsimp [m]
          rw [indicator_of_mem hi]
          exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by norm_num) _)
        rw [Real.norm_eq_abs, hz, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((hnorm u y).trans_eq
          (a.norm_normal _))).trans hmaj
      · by_cases hj : y ∈ (q j).openTile
        · have hz : err y = 0 := by simp [err, hown j hj, hi]
          simpa [hz] using hnn y
        · have hu : y ∈ U := ⟨hv, fun h => by
            obtain ⟨k, hk⟩ := mem_iUnion.mp h
            by_cases hki : k = i
            · exact hi ((hy i).mp (hki ▸ hk))
            by_cases hkj : k = j
            · exact hj ((hy j).mp (hkj ▸ hk))
            exact hp.1 k hki hkj hk⟩
          have hz : f y = 0 := Finset.sum_eq_zero fun k _ => indicator_of_notMem
            (fun hk => hu.2 (mem_iUnion.mpr ⟨k, (q k).openTile_subset_closedTile hk⟩)) _
          simpa [err, hz, m, hi, hu, Real.norm_eq_abs] using
            (hnorm (F j) y).trans (flux_norm_le bound _)
    · have hz (v : Space) : d v y = 0 := by simp [d, fderiv_of_notMem_tsupport ℝ hs]
      have hf₀ : f y = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases h : y ∈ (q k).openTile <;> simp [h, hz]
      have he : err y = 0 := by by_cases h : y ∈ S <;> simp [err, h, hf₀, hz]
      simpa [he] using hnn y
  have hm' : (∫ y, m y) = |J| + 2 * volume.real U := by
    rw [show (∫ y, m y) = (∫ y, S.indicator (fun _ => |J|) y) +
        ∫ y, U.indicator (fun _ => (2 : ℝ)) y from integral_add
          ((integrable_indicator_iff hS).mpr (integrableOn_const (by simp [S])))
          ((integrable_indicator_iff hU).mpr (integrableOn_const hUf)),
      integral_indicator_const _ hS, integral_indicator_const _ hU]
    simp [S, measureReal_def, mul_comm]
  rw [← hh]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm err).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hm hpoint).trans_eq hm')

/-- The manuscript's estimate linear in waste holds on a neighborhood of any
regular limiting face contact, uniformly for all normalized odd weights and
compactly supported tests with gradient bounded by one. -/
theorem local_conservation_at_face_contact {ι : Type*} [Fintype ι] {q : ℕ → ι → UnitCube 3}
    {Q : ι → UnitCube 3} (ht : ∀ i,
      Tendsto (fun n => (q n i).parameters) atTop (𝓝 (Q i).parameters))
    (hd : ∀ n, Pairwise fun i j => Disjoint (q n i).openTile (q n j).openTile)
    {i j : ι} {a b : SignedAxis} {p : Point 3} (h : FaceContact Q i j a b p) {R : ℝ} (hR : 0 < R) :
    ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ (ψ : Space → ℝ) (χ : Point 3 → ℝ),
      Function.Odd ψ → LipschitzOnWith 1 ψ (Metric.sphere 0 1) → (∀ v, ‖v‖ = 1 → |ψ v| ≤ 1) →
      ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ Metric.ball p ρ →
      (∀ x, ‖fderiv ℝ χ x‖ ≤ 1) →
      |testFlux (q n) ψ χ| ≤ C * volume.real (Metric.ball p R \ ⋃ k, (q n k).closedTile) := by
  obtain ⟨r, hr, hmatch⟩ := face_matching_at_contact ht hd h hR
  obtain ⟨ρ, hρ, patch⟩ := h.eventually_neighborhood ht hR
  have hpos : 0 < 2*r^3 := by positivity
  refine ⟨ρ, hρ, 3/(2*r^3)+2, by positivity, ?_⟩
  filter_upwards [patch, hmatch] with n hpatch hM
  intro ψ χ odd lip bound smooth compact supp grad
  have H := flux_estimate_on_patch (q n) (hd n) Metric.isOpen_ball Metric.isOpen_ball.measurableSet
    (ne_top_of_le_ne_top (isCompact_closedBall p R).measure_ne_top
      (measure_mono Metric.ball_subset_closedBall)) hpatch bound smooth compact supp grad
  let w := volume.real (Metric.ball p R \ ⋃ k, (q n k).closedTile)
  have hn : ‖a.normal (q n i) - b.normal (q n j)‖ ≤ w / (2*r^3) :=
    (le_div_iff₀ hpos).mpr (by linarith only [hM.2.2])
  have hj := normal_jump a b (q n i) (q n j) odd lip bound
  apply H.trans
  change _ + 2 * w ≤ _
  calc
    _ ≤ 3 * (w/(2*r^3)) + 2*w := by linarith only [hj, hn]
    _ = _ := by ring

/-- Relative interior of the face at intrinsic signed coordinate `h`. -/
def SignedAxis.relativeFace (a : SignedAxis) (q : UnitCube 3) (h : ℝ) : Set (Point 3) :=
  {p | a.coord q p = h ∧ ∀ l ≠ a.axis, |q.coord p l| < 1 / 2}

private theorem inactive_near {p : Point 3} (a : SignedAxis) (A : UnitCube 3)
    (interior : ∀ l ≠ a.axis, |A.coord p l| < 1 / 2) :
    ∀ᶠ y in 𝓝 p, ∀ l ≠ a.axis, |A.coord y l| < 1 / 2 := by
  apply eventually_all.mpr
  intro l
  by_cases he : l = a.axis
  · exact Eventually.of_forall fun _ hn => (hn he).elim
  · have hc := ((continuous_apply l).comp A.continuous_coord).tendsto p
    exact (hc.abs.eventually_lt_const (interior l he)).mono fun _ hh _ => hh

private theorem signed_coord_continuous (a : SignedAxis) (A : UnitCube 3) :
    Continuous (a.coord A) :=
  continuous_const.mul ((continuous_apply _).comp A.continuous_coord)

/-- At a meeting of the relative interiors of two faces in a packing, disjointness
forces their signed normals to agree exactly. The two cubes fill a neighborhood
of the contact. -/
theorem opposing_faces_at_relative_interiors {a b : SignedAxis} {A B : UnitCube 3} {p : Point 3}
    (hd : Disjoint A.openTile B.openTile) (ha : p ∈ a.relativeFace A (1 / 2))
    (hb : p ∈ b.relativeFace B (-(1 / 2))) :
    a.normal A = b.normal B ∧ A.closedTile ∪ B.closedTile ∈ 𝓝 p := by
  have hlo : -(1 / 2) < a.coord A p := by rw [ha.1]; norm_num
  have hhi : b.coord B p < 1 / 2 := by rw [hb.1]; norm_num
  have near := (inactive_near a A ha.2).and ((inactive_near b B hb.2).and
    (((signed_coord_continuous a A).tendsto p |>.eventually_const_lt hlo).and
     ((signed_coord_continuous b B).tendsto p |>.eventually_lt_const hhi)))
  have normal : a.normal A = b.normal B := by
    by_contra hn
    let v := b.normal B - a.normal A
    have hdot : ⟪a.normal A, b.normal B⟫ < 1 :=
      lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one (a.norm_normal A) (b.norm_normal B))
        (fun he => hn ((inner_eq_one_iff_of_norm_eq_one (a.norm_normal A) (b.norm_normal B)).mp he))
    have hvA : ⟪a.normal A, v⟫ < 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, a.norm_normal]
      linarith
    have hvB : 0 < ⟪b.normal B, v⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, b.norm_normal,
        real_inner_comm (a.normal A) (b.normal B)]
      linarith
    have hc : Continuous (fun t : ℝ => p + t • v.ofLp) := by fun_prop
    have ht₀ : Tendsto (fun t : ℝ => p + t • v.ofLp) (𝓝 0) (𝓝 p) := by
      simpa using hc.tendsto 0
    have ht := ht₀.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hpos, hA, hB, hl, hu⟩ := (pos.and (ht near)).exists
    apply disjoint_left.mp hd (openTile_of_signed (a := a) (abs_lt.mpr ⟨hl, ?_⟩) hA)
      (openTile_of_signed (a := b) (abs_lt.mpr ⟨?_, hu⟩) hB)
    · rw [a.coord_step, ha.1]
      linarith only [mul_neg_of_pos_of_neg hpos hvA]
    · rw [b.coord_step, hb.1]
      linarith only [mul_pos hpos hvB]
  refine ⟨normal, ?_⟩
  have shift (c : SignedAxis) (q : UnitCube 3) (y : Point 3) :
      c.coord q y = c.coord q p + ⟪c.normal q, WithLp.toLp 2 (y - p)⟫ := by
    have H := c.coord_step q p (WithLp.toLp 2 (y-p)) 1
    rwa [WithLp.ofLp_toLp, one_smul, show p + (y-p) = y by abel, one_mul] at H
  have closed (c : SignedAxis) (q : UnitCube 3) (y : Point 3) (hh : |c.coord q y| ≤ 1 / 2)
      (h : ∀ l ≠ c.axis, |q.coord y l| < 1 / 2) : y ∈ q.closedTile := by
    rw [c.abs_coord] at hh
    exact UnitCube.mem_closedTile.mpr fun l => if he : l = c.axis then he ▸ hh else (h l he).le
  filter_upwards [near] with y hy
  obtain ⟨hA, hB, hl, hu⟩ := hy
  by_cases h : a.coord A y ≤ 1 / 2
  · exact Or.inl (closed a A y (abs_le.mpr ⟨hl.le, h⟩) hA)
  · have offset : a.coord A y - b.coord B y = 1 := by
      rw [shift a A, shift b B, normal, ha.1, hb.1]
      ring
    exact Or.inr (closed b B y (abs_le.mpr ⟨by linarith, hu.le⟩) hB)

/-- In a disjoint family, the geometric contact assumptions follow from two
distinct labels whose relative face interiors meet. The chart's height
coordinate is chosen to increase along the lower face normal. -/
theorem FaceContact.of_relative_interiors {ι : Type*} {Q : ι → UnitCube 3}
    (hd : Pairwise fun i j => Disjoint (Q i).openTile (Q j).openTile)
    {i j : ι} (hij : i ≠ j) {a b : SignedAxis} {p : Point 3}
    (ha : p ∈ a.relativeFace (Q i) (1 / 2)) (hb : p ∈ b.relativeFace (Q j) (-(1 / 2)))
    (height : 0 < a.normal (Q i) 0) : FaceContact Q i j a b p := by
  obtain ⟨eqn, cover⟩ := opposing_faces_at_relative_interiors (hd hij) ha hb
  refine ⟨hij, ha.1, hb.1, height, eqn ▸ height, ha.2, hb.2, ?_⟩
  intro k hki hkj
  rw [← (Q k).closure_openTile, mem_closure_iff_nhds]
  intro hh
  obtain ⟨y, hy, hk⟩ := hh _ cover
  rcases hy with hi | hj
  · exact disjoint_left.mp ((hd hki).closure_right (Q k).isOpen_openTile) hk
      ((Q i).closure_openTile.symm ▸ hi)
  · exact disjoint_left.mp ((hd hkj).closure_right (Q k).isOpen_openTile) hk
      ((Q j).closure_openTile.symm ▸ hj)

end SquarePacking.HypercubePacking.Junction
