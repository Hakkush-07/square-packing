module

public import SquarePacking.SquareCovering.Sharp.ContactOverlap
public import SquarePacking.WastedSpace.SharpWaste.Charging.RowKeys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reversed face differences and the two contact slots per tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

namespace CoverPair

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {a t B ρ h p D M L η δ : ℝ} {i j k : ℤ} {f g : ℤ → ι} {w : ℝ → ℝ}

/-- The sign of the jump is supplied by the two tiles covering their
trimmed band together. The same lower tile is used on the two sides. -/
structure Ordered (tile : ι → UnitSquare) (d : TransportDirection)
    (f : ℤ → ι) (i j : ℤ) (η : ℝ) : Prop where
  cover : PlaneCover tile
  privateFace : ∀ k ∈ Finset.Icc i j, ∀ m x v, (Contact.mk d (f k) m).Valid tile η x v →
    Isolated tile η (Contact.mk d (f k) m)

variable (P : PairRows tile d a D t B ρ h p i j f g)
    {τ κ : ℝ} (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)
    (O : Ordered tile d f i j η) (W : Padded w D M L)
include P

def data (P : PairRows tile d a D t B ρ h p i j f g) (C : Accuracy τ ρ η κ)
    (tiny : 2 * B ≤ η / 64)
    (O : Ordered tile d f i j η)
    (W : Padded w D M L) : Interface ℤ η p (1 - p) where
  indices := Finset.Icc i j
  tiles k := triple tile d (g (k - 1)) (f k) (g k)
  weight k := w (h + k - a)
  range _ _ := W.range _
  aligned _ hk := (P.contacts C tiny hk).1
  sign := -1
  unit := by norm_num
  slopesAt k hk := by
    obtain ⟨h, left, right⟩ := P.contacts C tiny hk
    simp only [neg_one_mul]
    exact ⟨(O.privateFace k hk _ _ _ left).slope O.cover left,
      (O.privateFace k hk _ _ _ right).slope O.cover right⟩

include C tiny O W in
theorem neighbors : (data P C tiny O W).Neighbors (Band.shift i j) L := by
  refine ⟨fun _ m => Band.forward m, fun _ m => Band.back m, ?_, fun _ m => P.band.increment W m⟩
  intro k hk nz
  change k ∈ Finset.Icc i j at hk
  rw [Band.prev hk, ite_eq_right (show k ≠ i from fun eq => by
    subst k; exact nz (P.band.first_zero W))]
  rfl

include C tiny O W in
theorem deviation (small : 2 * B ≤ 1 / 640) (s : ℝ) :
    let R := data P C tiny O W
    (∑ k ∈ R.indices, |Real.tan (R.tiles k).right.angle|) ≤ 4 * B ∧
      R.sum (Interface.deviations s) ≤ 8 * B + 2 * D * |s| := by
  intro R
  let H := fun k => |Real.tan (d.sectionTile (tile (g k))).angle|
  have sum {e : ℤ → ℤ} (inj : Function.Injective e)
      (inset : ∀ k ∈ Finset.Icc i j, e k ∈ Finset.Icc (i - 1) j) :
      (∑ k ∈ Finset.Icc i j, H (e k)) ≤ 4 * B := by
    apply le_trans _ (P.slopes small)
    exact Finset.sum_le_sum_of_injOn e inj.injOn (Finset.image_subset_iff.mpr inset)
      (fun _ _ => le_rfl) (fun _ _ _ => abs_nonneg _)
  have right := sum Function.injective_id (fun k hk => Finset.Icc_subset_Icc (by omega) le_rfl hk)
  have left := sum (e := fun k => k - 1) (fun _ _ h => sub_left_inj.mp h)
    (fun _ => PairRows.previous)
  refine ⟨right, ?_⟩
  apply le_trans (b := ∑ k ∈ Finset.Icc i j, (H (k - 1) + |s| + (H k + |s|)))
  · apply Finset.sum_le_sum
    intro k hk
    apply (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) (R.range k hk).2).trans
    exact add_le_add (abs_sub ..) (abs_sub ..)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  change (∑ k ∈ Finset.Icc i j, H k) ≤ 4 * B at right
  linarith only [left, right, mul_le_mul_of_nonneg_right P.band.count (abs_nonneg s)]

include C tiny O W in
theorem assigned {α : Type*} {Z : Windows α} {z : α} {Q : Piece ℤ η ρ κ}
    (hp : Q.p = p) (hq : Q.q = 1 - p)
    (hi : Q.rows.indices = Finset.Icc i j)
    (tiles : Q.rows.tiles = (data P C tiny O W).tiles)
    (use : ∀ x ∈ slabSlots Q, SlabUse Z tile (PairRows.key d f g x) z Q.t) :
    Assigned Z tile d z Q (PairRows.key d f g) := by
  refine ⟨?_, fun _ => rfl, fun x => by rw [tiles]; rfl, ?_, use, ?_⟩
  · rw [slabSlots,hi]
    exact P.keys_once (by linarith [C.bounds.1,C.small,C.narrow])
  · rintro ⟨m,v⟩
    cases v <;> simp [Piece.neighbor,tiles,data,triple,PairRows.key,Contact.high]
  rintro ⟨m,v⟩ hx
  rw [slabSlots,hi] at hx
  have c := P.contacts C tiny (Finset.mem_product.mp hx).1
  unfold Piece.mid Piece.width
  rw [tiles,hp,hq]
  cases v
  · exact c.2.2
  · exact c.2.1

end CoverPair

end SquarePacking.SquareCovering.Sharp
