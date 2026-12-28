module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Removal
public import SquarePacking.WastedSpace.SharpWaste.VectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform multiplicity of contacts around one tile
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {ι : Type} {tile : ι → UnitSquare} {η c w : ℝ}

theorem contact_near {k : Contact ι} (v : k.Valid tile η c w) :
    (tile k.upper).center ∈ disk (tile k.lower).center 4 := by
  have trim := v.segment.safe c ⟨by linarith [v.segment.length],by linarith [v.segment.length]⟩
  have near : |(k.high tile).center.1 - (k.low tile).center.1| ≤ 2 ∧
      |(k.high tile).center.2 - (k.low tile).center.2| ≤ 2 := by
    have hx := abs_le.mp trim.xa
    have hy := abs_le.mp trim.xb
    have hz := abs_le.mp trim.pitch
    constructor <;> rw [abs_le] <;> constructor <;> linarith [trim.pos,trim.small]
  let a := (tile k.upper).center
  let b := (tile k.lower).center
  have pair : |a.1 - b.1| ≤ 2 ∧ |a.2 - b.2| ≤ 2 := by
    rcases k with ⟨d,u,v⟩
    cases d
    · exact near
    · exact near.symm
  change dist (Complex.measurableEquivRealProd.symm a)
    (Complex.measurableEquivRealProd.symm b) < 4
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4), Complex.sq_norm]
  change (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2) < 4 ^ 2
  nlinarith [sq_abs (a.1 - b.1),sq_abs (a.2 - b.2),
    pow_le_pow_left₀ (abs_nonneg _) pair.1 2,pow_le_pow_left₀ (abs_nonneg _) pair.2 2]

/-- Count ordered contacts by their upper tile and one of the two normals. -/
theorem contact_count (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (F : Family tile η) (i : ι) [DecidableEq ι] :
    ((F.keys.filter fun k => k.lower = i).card : ℝ) ≤ 2 * (diskArea 5).toReal := by
  classical
  let S := F.keys.filter fun k => k.lower = i
  let T := S.image Contact.upper
  have near := card_centers_in_disk_le tile hd (tile i).center 4 T (by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hk
    rw [← eq]
    exact contact_near (F.valid k mem))
  have count : (T.card : ℝ) ≤ (diskArea 5).toReal := by
    norm_num at near
    simpa using ENNReal.toReal_mono (diskArea_ne_top _) near
  let axis : TransportDirection → Bool
    | .vertical => true
    | .horizontal => false
  have size : S.card ≤ (Finset.univ (α := Bool) ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun k => (axis k.normal,k.upper))
    · exact fun k hk => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ hk⟩
    rintro ⟨d,u,v⟩ h ⟨e,u',v'⟩ h' same
    have a : u = i := (Finset.mem_filter.mp h).2
    have b : u' = i := (Finset.mem_filter.mp h').2
    subst u u'
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj same
    change v = v' at h₂
    subst v'
    cases d <;> cases e <;> first | rfl | contradiction
  rw [Finset.card_product,show (Finset.univ (α := Bool)).card = 2 from rfl] at size
  exact le_trans (by exact_mod_cast size : (S.card : ℝ) ≤ 2 * T.card) (by linarith)

end SquarePacking.WastedSpace.SharpWaste.Gap
