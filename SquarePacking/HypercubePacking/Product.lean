module

public import SquarePacking.HypercubePacking.Deficiency

/-! # Products of rotated hypercube packings

The Cartesian product of two independently oriented unit hypercubes is a
unit hypercube with a block diagonal orientation. Taking products multiplies
packing counts at a fixed side and below a strict side threshold.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.HypercubePacking

namespace UnitCube

variable {d e : ℕ}

/-- Split the Euclidean coordinates into the two orthogonal blocks. -/
def splitAxes : Euclidean (d + e) ≃ₗᵢ[ℝ] WithLp 2 (Euclidean d × Euclidean e) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

/-- A product of arbitrarily oriented unit cubes in complementary coordinate spaces. -/
def product (q : UnitCube d) (r : UnitCube e) : UnitCube (d + e) where
  center := Fin.append q.center r.center
  orientation := (splitAxes.trans (q.orientation.withLpProdCongr 2 r.orientation)).trans
    splitAxes.symm

private theorem product_coord_left (q : UnitCube d) (r : UnitCube e) (p : Point (d + e))
    (i : Fin d) : (q.product r).coord p (i.castAdd e) = q.coord (p ∘ Fin.castAdd e) i := by
  let v : Euclidean (d + e) := WithLp.toLp 2 (p - (q.product r).center)
  let u := (q.product r).orientation.symm v
  have h := congrArg (fun w : WithLp 2 (Euclidean d × Euclidean e) => w.ofLp.1 i)
    (splitAxes.apply_symm_apply ((q.orientation.withLpProdCongr 2 r.orientation).symm
      (splitAxes v)))
  change u (i.castAdd e) = _ at h ⊢
  apply h.trans
  change q.orientation.symm (WithLp.toLp 2 fun j => p (j.castAdd e) -
    Fin.append q.center r.center (j.castAdd e)) i = _
  simp only [Fin.append_left]
  rfl

private theorem product_coord_right (q : UnitCube d) (r : UnitCube e) (p : Point (d + e))
    (i : Fin e) : (q.product r).coord p (Fin.natAdd d i) = r.coord (p ∘ Fin.natAdd d) i := by
  let v : Euclidean (d + e) := WithLp.toLp 2 (p - (q.product r).center)
  let u := (q.product r).orientation.symm v
  have h := congrArg (fun w : WithLp 2 (Euclidean d × Euclidean e) => w.ofLp.2 i)
    (splitAxes.apply_symm_apply ((q.orientation.withLpProdCongr 2 r.orientation).symm
      (splitAxes v)))
  change u (Fin.natAdd d i) = _ at h ⊢
  apply h.trans
  change r.orientation.symm (WithLp.toLp 2 fun j => p (Fin.natAdd d j) -
    Fin.append q.center r.center (Fin.natAdd d j)) i = _
  simp only [Fin.append_right]
  rfl

theorem mem_closedTile_product {q : UnitCube d} {r : UnitCube e} {p : Point (d + e)} :
    p ∈ (q.product r).closedTile ↔ p ∘ Fin.castAdd e ∈ q.closedTile ∧
      p ∘ Fin.natAdd d ∈ r.closedTile := by
  simp only [mem_closedTile, Fin.forall_fin_add, product_coord_left, product_coord_right]

theorem mem_openTile_product {q : UnitCube d} {r : UnitCube e} {p : Point (d + e)} :
    p ∈ (q.product r).openTile ↔ p ∘ Fin.castAdd e ∈ q.openTile ∧
      p ∘ Fin.natAdd d ∈ r.openTile := by
  simp only [mem_openTile, Fin.forall_fin_add, product_coord_left, product_coord_right]

end UnitCube

/-- The two factor packings may use different side lengths. -/
def Packing.product {d e : ℕ} {ι κ : Type*} {x y : ℝ} (P : Packing d ι x) (Q : Packing e κ y) :
    Packing (d + e) (ι × κ) (max x y) where
  tile i := (P.tile i.1).product (Q.tile i.2)
  contained i p hp := by
    obtain ⟨hl, hr⟩ := UnitCube.mem_closedTile_product.mp hp
    obtain ⟨hl₀, hl₁⟩ := P.contained i.1 hl
    obtain ⟨hr₀, hr₁⟩ := Q.contained i.2 hr
    exact ⟨(Fin.forall_fin_add _).mpr ⟨hl₀, hr₀⟩, (Fin.forall_fin_add _).mpr
      ⟨fun j => (hl₁ j).trans (le_max_left ..), fun j => (hr₁ j).trans (le_max_right ..)⟩⟩
  disjoint i j hij := by
    apply disjoint_left.mpr
    intro p hi hj
    obtain ⟨hi₁, hi₂⟩ := UnitCube.mem_openTile_product.mp hi
    obtain ⟨hj₁, hj₂⟩ := UnitCube.mem_openTile_product.mp hj
    by_cases he : i.1 = j.1
    · exact disjoint_left.mp (Q.disjoint (fun h => hij (Prod.ext he h))) hi₂ hj₂
    · exact disjoint_left.mp (P.disjoint he) hi₁ hj₁

theorem packingNumber_product_le (d e : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    packingNumber d x * packingNumber e x ≤ packingNumber (d + e) x := by
  obtain ⟨P⟩ := packingNumber_attained d x
  obtain ⟨Q⟩ := packingNumber_attained e x
  simpa only [max_self, Fintype.card_prod, Fintype.card_fin] using
    (P.product Q).card_le_packingNumber (hx.trans (le_max_left ..))

/-- Wasted volume of a product packing, with the overlap correction dropped. -/
theorem minimumWaste_add_dim_le (d e : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    minimumWaste (d + e) x ≤ x ^ d * minimumWaste e x + x ^ e * minimumWaste d x := by
  have h : (packingNumber d x : ℝ) * packingNumber e x ≤ packingNumber (d + e) x := by
    exact_mod_cast packingNumber_product_le d e hx
  have hW := mul_nonneg (minimumWaste_nonneg (d := d) hx) (minimumWaste_nonneg (d := e) hx)
  unfold minimumWaste at *
  rw [pow_add]
  nlinarith only [h, hW]

theorem strictPackingNumber_product_le (d e : ℕ) [NeZero d] [NeZero e] {k : ℕ} (hk : 0 < k) :
    strictPackingNumber d k * strictPackingNumber e k ≤ strictPackingNumber (d + e) k := by
  let : NeZero (d + e) := ⟨by have := NeZero.pos d; omega⟩
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hxl⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (d := d) hk)
  obtain ⟨y, ⟨hy, ⟨Q⟩⟩, hyl⟩ := minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (d := e) hk)
  have hm := hx.trans (le_max_left x y)
  have h := ((P.product Q).card_le_packingNumber hm).trans (packingNumber_le_strict hm
    (max_lt hxl hyl))
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

end SquarePacking.HypercubePacking
