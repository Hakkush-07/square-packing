module

public import SquarePacking.HypercubePacking.Deficiency
public import SquarePacking.Deficiency.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases

/-! # Equivalence of the orthogonal-frame and angle models in the plane -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking

private def pair (v : Point 2) : SquarePacking.Point := (v 0, v 1)
private def vector (v : SquarePacking.Point) : Point 2 := ![v.1, v.2]

private theorem vector_pair (v : Point 2) : vector (pair v) = v := by
  funext j
  fin_cases j <;> rfl

private def complexFrame (q : SquarePacking.UnitSquare) (flip : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if flip then Complex.conjLIE.trans (rotation (Circle.exp q.angle))
  else rotation (Circle.exp q.angle)

private def squareCube (q : SquarePacking.UnitSquare) (flip : Bool) : UnitCube 2 where
  center := vector q.center
  orientation :=
    (Complex.orthonormalBasisOneI.repr.symm.trans (complexFrame q flip)).trans
      Complex.orthonormalBasisOneI.repr

private theorem exists_squareCube (q : UnitCube 2) :
    ∃ s : SquarePacking.UnitSquare, ∃ flip, squareCube s flip = q := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨a, hor⟩ := linear_isometry_complex ((e.trans q.orientation).trans e.symm)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨⟨pair q.center, θ⟩, ?_⟩
  have lift (f : ℂ ≃ₗᵢ[ℝ] ℂ) (h : (e.trans q.orientation).trans e.symm = f) :
      (e.symm.trans f).trans e = q.orientation := by
    apply LinearIsometryEquiv.ext
    intro v
    simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using congrArg (fun g : ℂ ≃ₗᵢ[ℝ] ℂ => e (g (e.symm v))) h.symm
  rcases hor with hor | hor
  · refine ⟨false, ?_⟩
    unfold squareCube
    rw [vector_pair, show (e.symm.trans (complexFrame ⟨pair q.center, θ⟩ false)).trans e =
      q.orientation from lift _ hor]
  · refine ⟨true, ?_⟩
    unfold squareCube
    rw [vector_pair, show (e.symm.trans (complexFrame ⟨pair q.center, θ⟩ true)).trans e =
      q.orientation from lift _ hor]

private theorem squareCube_coords (q : SquarePacking.UnitSquare) (flip : Bool) (v : Point 2) :
    (squareCube q flip).coord v 0 = (q.coord (pair v)).1 ∧
    |(squareCube q flip).coord v 1| = |(q.coord (pair v)).2| := by
  let z : ℂ := ((v 0 - q.center.1 : ℝ) : ℂ) + ((v 1 - q.center.2 : ℝ) : ℂ) * Complex.I
  let w := rotation (Circle.exp (-q.angle)) z
  have h : (squareCube q flip).coord v =
      (WithLp.ofLp (Complex.orthonormalBasisOneI.repr (if flip then starRingEnd ℂ w else w))) := by
    change WithLp.ofLp (((complexFrame q flip).symm.trans Complex.orthonormalBasisOneI.repr)
      (Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 (v - vector q.center)))) = _
    have hz : Complex.orthonormalBasisOneI.repr.symm
        (WithLp.toLp 2 (v - vector q.center)) = z := rfl
    rw [hz]
    cases flip
    · change WithLp.ofLp (Complex.orthonormalBasisOneI.repr ((rotation _).symm z)) = _
      rw [rotation_symm, ← Circle.exp_neg]; rfl
    · change WithLp.ofLp (Complex.orthonormalBasisOneI.repr
        (Complex.conjLIE.symm ((rotation _).symm z))) = _
      rw [rotation_symm, ← Circle.exp_neg]; rfl
  have hw : w.re = (q.coord (pair v)).1 ∧ w.im = (q.coord (pair v)).2 := by
    simp only [w, z, rotation_apply, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, UnitSquare.coord, pair]
    constructor <;> ring
  rw [h, ← hw.1, ← hw.2]
  cases flip <;> simp

private theorem squareCube_closed (q : SquarePacking.UnitSquare) (flip : Bool) :
    (squareCube q flip).closedTile = pair ⁻¹' q.closedTile := by
  ext v
  rw [UnitCube.mem_closedTile, Fin.forall_fin_two, (squareCube_coords q flip v).1,
    (squareCube_coords q flip v).2]
  change _ ↔ (_ ∈ Icc _ _ ∧ _ ∈ Icc _ _)
  simp only [abs_le, mem_Icc]

private theorem squareCube_open (q : SquarePacking.UnitSquare) (flip : Bool) :
    (squareCube q flip).openTile = pair ⁻¹' q.openTile := by
  ext v
  rw [UnitCube.mem_openTile, Fin.forall_fin_two, (squareCube_coords q flip v).1,
    (squareCube_coords q flip v).2]
  simp [UnitSquare.openTile, abs_lt]

private theorem container_two (x : ℝ) : container 2 x = pair ⁻¹' rect x x := by
  ext v
  change ((∀ i, 0 ≤ v i) ∧ ∀ i, v i ≤ x) ↔ _
  simp [pair, rect, Fin.forall_fin_two, and_assoc, and_left_comm]

/-- Reflections of an orthogonal frame give the same tile as an angular square. -/
theorem nonempty_packing_two_iff {ι : Type*} {x : ℝ} :
    Nonempty (Packing 2 ι x) ↔ Nonempty (SquarePacking.Packing ι x x) := by
  constructor
  · rintro ⟨P⟩
    choose s flip he using fun i => exists_squareCube (P.tile i)
    refine ⟨⟨s, fun i p hp => ?_, fun i j hij => Set.disjoint_left.mpr fun p hi hj => ?_⟩⟩
    · have h := P.contained i
      rw [← he i, squareCube_closed, container_two] at h
      exact h (a := vector p) hp
    · have hd := Set.disjoint_left.mp (P.disjoint hij)
      apply hd (a := vector p)
      · rw [← he i, squareCube_open]; exact hi
      · rw [← he j, squareCube_open]; exact hj
  · rintro ⟨P⟩
    refine ⟨⟨fun i => squareCube (P.tile i) false, fun i => ?_, fun i j hij => ?_⟩⟩
    · rw [squareCube_closed, container_two]
      exact preimage_mono (P.contained i)
    · change Disjoint (squareCube (P.tile i) false).openTile (squareCube (P.tile j) false).openTile
      rw [squareCube_open, squareCube_open]
      exact (P.disjoint hij).preimage pair

@[simp] theorem minimumSide_two (n : ℕ) : minimumSide 2 n = SquarePacking.minimumSide n := by
  apply congrArg sInf
  ext x
  exact and_congr_right' nonempty_packing_two_iff

@[simp] theorem packingNumber_two (x : ℝ) (hx : 0 ≤ x) :
    packingNumber 2 x = SquarePacking.packingNumber x x := by
  apply le_antisymm
  · obtain ⟨P⟩ := nonempty_packing_two_iff.mp (packingNumber_attained 2 x)
    simpa using P.card_le_packingNumber hx hx
  · obtain ⟨P⟩ := nonempty_packing_two_iff.mpr (SquarePacking.packingNumber_attained x x)
    simpa using P.card_le_packingNumber hx

@[simp] theorem minimumWaste_two (x : ℝ) (hx : 0 ≤ x) :
    minimumWaste 2 x = SquarePacking.minimumWaste x := by
  simp [minimumWaste, SquarePacking.minimumWaste, hx, pow_two]

@[simp] theorem strictPackingNumber_two (k : ℕ) :
    strictPackingNumber 2 k = SquarePacking.strictPackingNumber k := by
  simp only [strictPackingNumber, SquarePacking.strictPackingNumber, minimumSide_two]

@[simp] theorem cStar_two {k : ℕ} (hk : 0 < k) : cStar 2 k = SquarePacking.cStar k := by
  have h := packingDeficiency_eq_cStar_add_one (d := 2) hk
  have hp := SquarePacking.packingDeficiency_eq_cStar_add_one hk
  rw [packingDeficiency, strictPackingNumber_two] at h
  rw [SquarePacking.packingDeficiency] at hp
  omega

end SquarePacking.HypercubePacking
