module

public import SquarePacking.HypercubePacking.FaceSections
public import SquarePacking.HypercubePacking.OrthogonalFitting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-! # Inscribing a unit square in a planar section -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking

variable {m : ℕ}

private theorem face_displacement (r : Point m) (p c : SquarePacking.Point) :
    faceCoordinates m (r,p) - faceCoordinates m (r,c) =
      (p.1-c.1) • faceCoordinates m (0,(1,0)) + (p.2-c.2) • faceCoordinates m (0,(0,1)) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, faceCoordinates_apply, smul_eq_mul]
  cases j with
  | inl i => simp
  | inr i => fin_cases i <;> simp

/-- Intrinsic coordinates of the two physical coordinate directions in the slice. -/
def UnitCube.faceX (q : UnitCube (m + 2)) : Point (m + 2) := q.frame (faceCoordinates m (0,(1,0)))
def UnitCube.faceY (q : UnitCube (m + 2)) : Point (m + 2) := q.frame (faceCoordinates m (0,(0,1)))

private theorem face_coord (q : UnitCube (m + 2)) (r : Point m) (p c : SquarePacking.Point) :
    q.coord (faceCoordinates m (r,p)) = q.coord (faceCoordinates m (r,c)) +
      (p.1-c.1) • q.faceX + (p.2-c.2) • q.faceY := by
  rw [UnitCube.coord, show faceCoordinates m (r,p) - q.center =
    (faceCoordinates m (r,c) - q.center) + (faceCoordinates m (r,p) - faceCoordinates m (r,c))
    by abel, face_displacement, map_add, map_add, map_smul, map_smul, ← add_assoc]
  rfl

/-- The width test gives an actual angle-model unit square in the section, at the
specified center. Each inequality is along one intrinsic axis of the hypercube. -/
theorem UnitCube.exists_inscribed_square_of_widths (q : UnitCube (m + 2))
    (r : Point m) (c : SquarePacking.Point) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    (H : ∀ j, |q.coord (faceCoordinates m (r, c)) j| +
      (|q.faceX j * u + q.faceY j * v| + |q.faceY j * u - q.faceX j * v|) / 2 ≤ 1 / 2) :
    ∃ s : SquarePacking.UnitSquare, s.center = c ∧ s.closedTile ⊆ faceSection r q.closedTile := by
  let z : ℂ := ⟨u,v⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]; nlinarith only [huv]
  have hcos : Real.cos z.arg = u := by simpa [hz,z] using Complex.norm_mul_cos_arg z
  have hsin : Real.sin z.arg = v := by simpa [hz,z] using Complex.norm_mul_sin_arg z
  let s : SquarePacking.UnitSquare := ⟨c,z.arg⟩
  refine ⟨s,rfl,fun p hp => UnitCube.mem_closedTile.mpr fun j => ?_⟩
  have hw : |(s.coord p).1| ≤ 1/2 ∧ |(s.coord p).2| ≤ 1/2 := by
    change (_ ∈ Icc _ _ ∧ _ ∈ Icc _ _) at hp
    exact ⟨abs_le.mpr hp.1, abs_le.mpr hp.2⟩
  let α := (s.coord p).1
  let β := (s.coord p).2
  have hxy := s.verticalLine_coord p
  have hx : p.1-c.1 = α*u - β*v := by
    have h := congrArg Prod.fst hxy
    change c.1 + α * Real.cos z.arg - β * Real.sin z.arg = p.1 at h
    linarith [show c.1 + α*u - β*v = p.1 by simpa [hcos,hsin] using h]
  have hy : p.2-c.2 = α*v + β*u := by
    have h := congrArg Prod.snd hxy
    change c.2 + α * Real.sin z.arg + β * Real.cos z.arg = p.2 at h
    linarith [show c.2 + α*v + β*u = p.2 by simpa [hcos,hsin] using h]
  rw [face_coord q r p c, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, hx, hy]
  let U := q.faceX j*u + q.faceY j*v
  let V := q.faceY j*u - q.faceX j*v
  let t := q.coord (faceCoordinates m (r,c)) j
  change |t + _ + _| ≤ _
  rw [show t + (α*u-β*v)*q.faceX j + (α*v+β*u)*q.faceY j = t + α*U + β*V by dsimp [U,V]; ring]
  calc
    _ ≤ |t| + |α*U| + |β*V| := (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ 1/2 := by
      rw [abs_mul, abs_mul]
      linarith only [H j, mul_le_mul_of_nonneg_right hw.1 (abs_nonneg U),
        mul_le_mul_of_nonneg_right hw.2 (abs_nonneg V)]

private theorem sum_sq_plane (q : UnitCube (m + 2)) (p t : ℝ) :
    ∑ j, (q.faceX j*p + q.faceY j*t)^2 = p^2+t^2 := by
  let w := p • faceCoordinates m (0,(1,0)) + t • faceCoordinates m (0,(0,1))
  have he : q.frame w = p • q.faceX + t • q.faceY := by simp [w,UnitCube.faceX,UnitCube.faceY]
  have hn := q.orientation.symm.norm_map (WithLp.toLp 2 w)
  have hh := congrArg (· ^ 2) hn
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hh
  change ∑ j, (q.frame w j)^2 = ∑ j, (w j)^2 at hh
  rw [he, ← finSumFinEquiv.sum_comp (fun j => w j ^ 2), Fintype.sum_sum_type] at hh
  simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, faceCoordinates_apply,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two] at hh
  simpa [mul_comm] using hh

/-- A centered pair of intrinsic coordinates can always accommodate the full
width of a planar unit square. Small offsets and projected widths in the
other coordinates ensure the whole square stays in the tile. -/
theorem UnitCube.exists_inscribed_square_of_two_axes (q : UnitCube (m + 2))
    (r : Point m) (c : SquarePacking.Point) (i j : Fin (m + 2)) (hij : i ≠ j)
    (hi : q.coord (faceCoordinates m (r, c)) i = 0) (hj : q.coord (faceCoordinates m (r, c)) j = 0)
    (hother : ∀ k, k ≠ i → k ≠ j → |q.coord (faceCoordinates m (r, c)) k| +
      (|q.faceX k| + |q.faceY k|) ≤ 1 / 2) :
    ∃ s : SquarePacking.UnitSquare, s.center = c ∧ s.closedTile ⊆ faceSection r q.closedTile := by
  classical
  have H (p t : ℝ) : (q.faceX i*p+q.faceY i*t)^2 + (q.faceX j*p+q.faceY j*t)^2 ≤ p^2+t^2 := by
    let f (k : Fin (m + 2)) := (q.faceX k*p + q.faceY k*t)^2
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset _))
      (f := f) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hij] at h
    exact h.trans_eq (sum_sq_plane q p t)
  obtain ⟨p,t,hn,hu,hv⟩ := orthogonal_fitting_coordinates _ _ _ _ H
  apply q.exists_inscribed_square_of_widths r c hn
  intro k
  rcases eq_or_ne k i with rfl | hki
  · rw [hi,abs_zero,zero_add]; linarith
  rcases eq_or_ne k j with rfl | hkj
  · rw [hj,abs_zero,zero_add]; linarith
  have hp : |p| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]; nlinarith [sq_nonneg t]
  have ht : |t| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]; nlinarith [sq_nonneg p]
  have width (a b : ℝ) : |a*p+b*t| ≤ |a|+|b| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp)
      (mul_le_of_le_one_right (abs_nonneg _) ht)
  have h := width (q.faceY k) (-q.faceX k)
  rw [neg_mul,← sub_eq_add_neg,abs_neg] at h
  linarith only [hother k hki hkj,width (q.faceX k) (q.faceY k),h]

open MeasureTheory

/-- Squared tangential components of all intrinsic axes except the two used
to project the section. The value is zero for a section parallel to their face. -/
def UnitCube.transverseEnergy (q : UnitCube (m + 2)) (i j : Fin (m + 2)) : ℝ :=
  ∑ k ∈ ({i, j} : Finset _)ᶜ, (q.faceX k ^ 2 + q.faceY k ^ 2)

private def projectionMatrix (q : UnitCube (m + 2)) (i j : Fin (m + 2)) :
    Matrix (Fin 2) (Fin 2) ℝ := !![q.faceX i, q.faceY i; q.faceX j, q.faceY j]

private theorem det_sq_lower (q : UnitCube (m + 2)) {i j : Fin (m + 2)} (hij : i ≠ j) :
    1 - q.transverseEnergy i j ≤ (projectionMatrix q i j).det ^ 2 := by
  let s := ({i, j} : Finset _)ᶜ
  let X := q.faceX
  let Y := q.faceY
  have split (f : Fin (m + 2) → ℝ) : ∑ k ∈ s, f k + (f i + f j) = ∑ k, f k := by
    simpa only [s, Finset.sum_pair hij] using Finset.sum_compl_add_sum {i, j} f
  have hx : ∑ k, X k ^ 2 = 1 := by simpa [X] using sum_sq_plane q 1 0
  have hy : ∑ k, Y k ^ 2 = 1 := by simpa [Y] using sum_sq_plane q 0 1
  have hxy : ∑ k, X k * Y k = 0 := by
    have h := sum_sq_plane q 1 1
    simp only [mul_one, one_pow] at h
    have he (k) : (q.faceX k + q.faceY k) ^ 2 = X k ^ 2 + Y k ^ 2 + 2 * (X k * Y k) := by
      dsimp [X, Y]; ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy] at h
    linarith
  let A := ∑ k ∈ s, X k ^ 2
  let B := ∑ k ∈ s, Y k ^ 2
  let C := ∑ k ∈ s, X k * Y k
  have ha : X i ^ 2 + X j ^ 2 = 1 - A := by linarith only [split (fun k => X k ^ 2), hx]
  have hb : Y i ^ 2 + Y j ^ 2 = 1 - B := by linarith only [split (fun k => Y k ^ 2), hy]
  have hc : X i * Y i + X j * Y j = -C := by linarith only [split (fun k => X k * Y k), hxy]
  have he : q.transverseEnergy i j = A + B := Finset.sum_add_distrib ..
  have hd : (projectionMatrix q i j).det ^ 2 =
      (X i ^ 2 + X j ^ 2) * (Y i ^ 2 + Y j ^ 2) - (X i * Y i + X j * Y j) ^ 2 := by
    rw [Matrix.det_fin_two]
    change (X i * Y j - Y i * X j) ^ 2 = _
    ring
  rw [hd, ha, hb, hc, he]
  have hcs : C ^ 2 ≤ A * B := Finset.sum_mul_sq_le_sq_mul_sq s X Y
  nlinarith only [hcs]

/-- Projection to two intrinsic coordinates sends the section into a unit
square. Its Jacobian gives a quadratic upper bound for the excess area. -/
theorem UnitCube.faceSection_area_le (q : UnitCube (m + 2)) (r : Point m)
    {i j : Fin (m + 2)} (hij : i ≠ j) (hsmall : q.transverseEnergy i j ≤ 1 / 2) :
    volume.real (faceSection r q.closedTile) ≤ 1 + 2 * q.transverseEnergy i j := by
  let A := projectionMatrix q i j
  let E := q.transverseEnergy i j
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd2 : 1 - E ≤ A.det ^ 2 := det_sq_lower q hij
  have hdet : 1 - E ≤ |A.det| := by
    apply (sq_le_sq₀ (by linarith : 0 ≤ 1 - E) (abs_nonneg _)).mp
    rw [sq_abs]
    nlinarith only [hd2, mul_nonneg hE (show 0 ≤ 1 - E by linarith)]
  have hpos : 0 < |A.det| := lt_of_lt_of_le (by linarith) hdet
  let e : (Fin 2 → ℝ) ≃ᵐ SquarePacking.Point := MeasurableEquiv.finTwoArrow
  let b := q.coord (faceCoordinates m (r, 0))
  let lo : Point 2 := ![-(1 / 2) - b i, -(1 / 2) - b j]
  let hi : Point 2 := ![1 / 2 - b i, 1 / 2 - b j]
  have hT : volume (Icc lo hi) = 1 := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_two]
    norm_num [lo, hi]
  have inc : e ⁻¹' faceSection r q.closedTile ⊆ A.toLin' ⁻¹' Icc lo hi := by
    intro u hu
    have ht := mem_closedTile.mp hu
    have hc (k : Fin (m + 2)) :
        q.coord (faceCoordinates m (r, e u)) k = b k + u 0 * q.faceX k + u 1 * q.faceY k := by
      simpa [b, e] using congrFun (face_coord q r (e u) 0) k
    have h (k) := abs_le.mp (ht k)
    have hi' := h i
    have hj' := h j
    change _ ≤ q.coord (faceCoordinates m (r, e u)) i ∧ _ at hi'
    change _ ≤ q.coord (faceCoordinates m (r, e u)) j ∧ _ at hj'
    rw [hc] at hi' hj'
    change (∀ k, lo k ≤ A.toLin' u k) ∧ (∀ k, A.toLin' u k ≤ hi k)
    constructor <;> intro k <;> fin_cases k <;>
      simp [lo, hi, A, projectionMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> linarith only [hi'.1, hi'.2, hj'.1, hj'.2]
  have hd : LinearMap.det A.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact abs_ne_zero.mp hpos.ne'
  have hm := measure_mono (μ := volume) inc
  rw [(volume_preserving_finTwoArrow ℝ).measure_preimage
      (measurableSet_faceSection q.isClosed_closedTile.measurableSet r).nullMeasurableSet,
    Measure.addHaar_preimage_linearMap volume hd, LinearMap.det_toLin', abs_inv, hT, mul_one] at hm
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)] at hr
  apply hr.trans
  apply (inv_le_iff_one_le_mul₀ hpos).mpr
  have hmul := mul_le_mul_of_nonneg_left hdet (show 0 ≤ 1 + 2 * E by linarith)
  nlinarith only [hmul, mul_nonneg hE (show 0 ≤ 1 - 2 * E by linarith)]

/-- The error of the two intrinsic coordinates which should vanish at the
center of an inscribed square, evaluated at a reference point in the slice. -/
def UnitCube.centerError (q : UnitCube (m + 2)) (r : Point m) (c : SquarePacking.Point)
    (i j : Fin (m + 2)) : ℝ :=
  |q.coord (faceCoordinates m (r, c)) i| + |q.coord (faceCoordinates m (r, c)) j|

/-- Correct an approximate center inside the same slice by solving for its two
free planar coordinates. The remaining widths allow for the size of this correction. -/
theorem UnitCube.exists_inscribed_square_near_face (q : UnitCube (m + 2)) (r : Point m)
    (c : SquarePacking.Point) {i j : Fin (m + 2)} (hij : i ≠ j)
    (hsmall : q.transverseEnergy i j ≤ 1 / 2)
    (hw : ∀ k, k ≠ i → k ≠ j → |q.coord (faceCoordinates m (r, c)) k| +
      (1 + 2 * q.centerError r c i j) * (|q.faceX k| + |q.faceY k|) ≤ 1 / 2) :
    ∃ s : SquarePacking.UnitSquare, s.closedTile ⊆ faceSection r q.closedTile := by
  let B := q.coord (faceCoordinates m (r, c))
  let D := q.faceX i * q.faceY j - q.faceY i * q.faceX j
  let e := q.centerError r c i j
  have hD2 : 1 - q.transverseEnergy i j ≤ D ^ 2 := by
    have hd : (projectionMatrix q i j).det = D := by rw [Matrix.det_fin_two]; rfl
    rw [← hd]
    exact det_sq_lower q hij
  have hD : 1 / 2 ≤ |D| := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg D)).mp
    rw [sq_abs]; linarith
  have hpos : 0 < |D| := by linarith
  have hne := abs_ne_zero.mp hpos.ne'
  have he : 0 ≤ e := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have entries (V : Point (m + 2)) (hV : ∑ k, V k ^ 2 = 1) (k) : |V k| ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun t => V t ^ 2)
      (fun t _ => sq_nonneg (V t)) (Finset.mem_univ k)
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs, one_pow, hV] using h
  have hx (k) : |q.faceX k| ≤ 1 := entries _ (by simpa using sum_sq_plane q 1 0) k
  have hy (k) : |q.faceY k| ≤ 1 := entries _ (by simpa using sum_sq_plane q 0 1) k
  let u := (q.faceY i * B j - q.faceY j * B i) / D
  let v := (q.faceX j * B i - q.faceX i * B j) / D
  have bound {s t b l : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (h : |b| + |l| = e) :
      |(s * b - t * l) / D| ≤ 2 * e := by
    rw [abs_div, div_le_iff₀ hpos]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg b),
      mul_le_mul_of_nonneg_right ht (abs_nonneg l), h, mul_le_mul_of_nonneg_left hD he]
  have hu : |u| ≤ 2 * e := bound (hy i) (hy j) (add_comm ..)
  have hv : |v| ≤ 2 * e := bound (hx j) (hx i) rfl
  let t : SquarePacking.Point := (c.1 + u, c.2 + v)
  have coordT (k) : q.coord (faceCoordinates m (r, t)) k =
      B k + u * q.faceX k + v * q.faceY k := by
    simpa [t, B] using congrFun (face_coord q r t c) k
  have h₁ : q.coord (faceCoordinates m (r, t)) i = 0 := by
    rw [coordT]
    dsimp only [u, v]
    field_simp [hne]
    dsimp [D]; ring
  have h₂ : q.coord (faceCoordinates m (r, t)) j = 0 := by
    rw [coordT]
    dsimp only [u, v]
    field_simp [hne]
    dsimp [D]; ring
  have hwidth (k) (hki : k ≠ i) (hkj : k ≠ j) : |q.coord (faceCoordinates m (r, t)) k| +
      (|q.faceX k| + |q.faceY k|) ≤ 1 / 2 := by
    rw [coordT]
    have hb := (abs_add_le (B k + u * q.faceX k) (v * q.faceY k)).trans
      (add_le_add (abs_add_le ..) le_rfl)
    rw [abs_mul, abs_mul] at hb
    have h := hw k hki hkj
    change |B k| + (1 + 2 * e) * (|q.faceX k| + |q.faceY k|) ≤ 1 / 2 at h
    linarith only [h, hb, mul_le_mul_of_nonneg_right hu (abs_nonneg (q.faceX k)),
      mul_le_mul_of_nonneg_right hv (abs_nonneg (q.faceY k))]
  obtain ⟨s, _, hs⟩ := q.exists_inscribed_square_of_two_axes r t i j hij h₁ h₂ hwidth
  exact ⟨s, hs⟩

end SquarePacking.HypercubePacking
