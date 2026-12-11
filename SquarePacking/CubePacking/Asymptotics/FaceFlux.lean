module

public import SquarePacking.HypercubePacking.WallFrame

/-! # Flux determined by the face normals of a unit cube -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

namespace SquarePacking.HypercubePacking.UnitCube

/-- The positive intrinsic normal of a face pair, in physical Euclidean coordinates. -/
def faceNormal (q : UnitCube 3) (j : Fin 3) : Euclidean 3 :=
  q.orientation (EuclideanSpace.single j 1)

/-- The intrinsic components of the constant tile flux are the values of its weight
on the three positive face normals. -/
def faceFlux (q : UnitCube 3) (ψ : Euclidean 3 → ℝ) : Euclidean 3 :=
  q.orientation (WithLp.toLp 2 (fun j => ψ (q.faceNormal j)))

theorem faceNormal_apply (q : UnitCube 3) (i j : Fin 3) :
    q.faceNormal j i = q.heightRow i j := by
  change q.frame.symm (Pi.single j 1) i = _
  simp [q.height_displacement, Pi.single_apply]

/-- Equation (1). On a face, only the value of the weight at that face normal survives. -/
theorem faceFlux_normal_trace (q : UnitCube 3) (ψ : Euclidean 3 → ℝ) (j : Fin 3) :
    ⟪q.faceFlux ψ, q.faceNormal j⟫ = ψ (q.faceNormal j) := by
  rw [faceFlux, faceNormal, q.orientation.inner_map_map, EuclideanSpace.inner_single_right]
  simp [faceNormal]

theorem faceFlux_neg_normal_trace (q : UnitCube 3) {ψ : Euclidean 3 → ℝ} (hψ : Function.Odd ψ)
    (j : Fin 3) : ⟪q.faceFlux ψ, -q.faceNormal j⟫ = ψ (-q.faceNormal j) := by
  rw [inner_neg_right, q.faceFlux_normal_trace, hψ]

theorem faceFlux_apply (q : UnitCube 3) (ψ : Euclidean 3 → ℝ) (i : Fin 3) :
    q.faceFlux ψ i = ∑ j, q.heightRow i j * ψ (q.faceNormal j) :=
  q.height_displacement i _

/-- The physical axis i is most nearly parallel to this intrinsic normal. -/
def dominantNormal (q : UnitCube 3) (i : Fin 3) : Fin 3 :=
  (Finset.exists_max_image Finset.univ (fun j => |q.heightRow i j|) Finset.univ_nonempty).choose

theorem le_dominantNormal (q : UnitCube 3) (i j : Fin 3) :
    |q.heightRow i j| ≤ |q.heightRow i (q.dominantNormal i)| :=
  (Finset.exists_max_image Finset.univ (fun j => |q.heightRow i j|)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ _)

private theorem sq_dominantNormal (q : UnitCube 3) (i : Fin 3) :
    1 ≤ 3 * (q.heightRow i (q.dominantNormal i)) ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_self_le_mul_self (abs_nonneg _) (q.le_dominantNormal i j)
  simpa only [← sq, sq_abs, q.sum_sq_heightRow, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using h

theorem dominantNormal_ne_zero (q : UnitCube 3) (i : Fin 3) :
    q.heightRow i (q.dominantNormal i) ≠ 0 := by
  intro he
  have h := q.sq_dominantNormal i
  rw [he] at h
  norm_num at h

/-- The weight used in the angular first moment. Its value on a coordinate axis is zero. -/
def angularWeight (i : Fin 3) (n : Euclidean 3) : ℝ :=
  n i * Real.sqrt (1 - (n i) ^ 2)

theorem angularWeight_odd (i : Fin 3) : Function.Odd (angularWeight i) := by
  intro n
  simp [angularWeight]

private def transverseCoords (i : Fin 3) (u : Euclidean 3) : Euclidean 2 :=
  WithLp.toLp 2 (fun j => u (i.succAbove j))

private theorem transverseCoords_sq (i : Fin 3) (u : Euclidean 3) :
    (u i) ^ 2 + ‖transverseCoords i u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
  rfl

private theorem transverseCoords_le (i : Fin 3) (u : Euclidean 3) :
    ‖transverseCoords i u‖ ≤ ‖u‖ := by
  nlinarith only [transverseCoords_sq i u, sq_nonneg (u i), norm_nonneg u]

/-- The angular weight is 2-Lipschitz on the unit sphere, including at its poles.
There its square-root factor is the norm of the transverse projection. -/
theorem angularWeight_lipschitzOn_sphere (i : Fin 3) :
    LipschitzOnWith 2 (angularWeight i) (Metric.sphere 0 1) := by
  have he (u : Euclidean 3) (hu : ‖u‖ = 1) :
      angularWeight i u = u i * ‖transverseCoords i u‖ := by
    unfold angularWeight
    congr 1
    have h := transverseCoords_sq i u
    rw [hu] at h
    rw [show 1 - (u i) ^ 2 = ‖transverseCoords i u‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  have hn : ‖transverseCoords i u - transverseCoords i v‖ ≤ ‖u-v‖ :=
    transverseCoords_le i (u-v)
  have ha := (abs_norm_sub_norm_le (transverseCoords i u) (transverseCoords i v)).trans hn
  have hb : |u i - v i| ≤ ‖u-v‖ := PiLp.norm_apply_le (u-v) i
  have hu₁ : |u i| ≤ 1 := (PiLp.norm_apply_le u i).trans_eq hu'
  have hv₁ := (transverseCoords_le i v).trans_eq hv'
  rw [Real.dist_eq, he u hu', he v hv', dist_eq_norm]
  change _ ≤ 2 * ‖u-v‖
  calc
    _ = |u i * (‖transverseCoords i u‖ - ‖transverseCoords i v‖) +
        (u i - v i) * ‖transverseCoords i v‖| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
      linarith only [mul_le_mul hu₁ ha (abs_nonneg _) zero_le_one,
        mul_le_mul hb hv₁ (norm_nonneg _) (norm_nonneg _)])


/-- The transverse width needed for the chord count is bounded by six times the physical
normal component of the angular flux. This is the geometric part of the first moment. -/
theorem residualWidth_le_angularFlux (q : UnitCube 3) (i : Fin 3) :
    q.residualWidth i (q.dominantNormal i) ≤ 6 * q.faceFlux (angularWeight i) i := by
  let j := q.dominantNormal i
  let a := q.heightRow i j
  let t := Real.sqrt (1 - a ^ 2)
  have hsum := Finset.add_sum_erase Finset.univ (fun l => (q.heightRow i l) ^ 2) (Finset.mem_univ j)
  rw [q.sum_sq_heightRow] at hsum
  have hrest (l : Fin 3) (hl : l ≠ j) : |q.heightRow i l| ≤ t := by
    have hh := Finset.single_le_sum (s := Finset.univ.erase j) (f := fun u => (q.heightRow i u) ^ 2)
      (fun u _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    dsimp only [a]
    linarith
  have hw : q.residualWidth i j ≤ 2 * t := by
    apply (Finset.sum_le_sum (s := Finset.univ.erase j) fun l hl =>
      hrest l (Finset.mem_erase.mp hl).1).trans_eq
    simp
  have hf := q.faceFlux_apply (angularWeight i) i
  simp only [angularWeight, faceNormal_apply, ← mul_assoc, ← sq] at hf
  have hterm := Finset.single_le_sum (s := Finset.univ)
    (f := fun l => (q.heightRow i l) ^ 2 * Real.sqrt (1 - (q.heightRow i l) ^ 2))
    (fun l _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ j)
  rw [← hf] at hterm
  have hlarge : 1 ≤ 3 * a ^ 2 := q.sq_dominantNormal i
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  change a ^ 2 * t ≤ _ at hterm
  nlinarith only [hw, hterm, mul_le_mul_of_nonneg_right hlarge ht]

end SquarePacking.HypercubePacking.UnitCube
