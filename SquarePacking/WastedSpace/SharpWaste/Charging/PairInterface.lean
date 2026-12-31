module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GridSelect
public import SquarePacking.WastedSpace.SharpWaste.Charging.HeightSum
public import SquarePacking.WastedSpace.SharpWaste.Charging.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interface carried by two continued rows

The nominal spacing fixes the two trim lengths.  The angle, pitch,
and height assumptions on each contact follow from the grid bounds.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {A : Finset ι} {a b t B ρ h p D M L η δ : ℝ} {i j k : ℤ}
    {f g : ℤ → ι} {w : ℝ → ℝ}

namespace PairRows

variable (P : PairRows tile d a D t B ρ h p i j f g)
    {τ κ : ℝ} (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)

theorem previous (hk : k ∈ Finset.Icc i j) : k - 1 ∈ Finset.Icc (i - 1) j := by
  simp only [Finset.mem_Icc] at hk ⊢
  omega

include P

theorem offsets (hk : k ∈ Finset.Icc i j) :
    RowState (transverse tile d 1) (level tile d) (g (k - 1)) (f k) t (1 - p) ρ (-1) (2 * B) ∧
    RowState (transverse tile d 1) (level tile d) (f k) (g k) t p ρ 1 (2 * B) := by
  obtain ⟨x,y⟩ := P.low k hk
  obtain ⟨l,u⟩ := P.high _ (previous hk)
  obtain ⟨r,v⟩ := P.high _ (Finset.Icc_subset_Icc (by omega) le_rfl hk)
  push_cast at l
  have nb := (abs_nonneg _).trans x
  refine ⟨⟨by norm_num, ⟨by linarith [P.spacing.2], by linarith [P.spacing.1]⟩,
    ?_, ?_, ?_⟩, ⟨abs_one, P.spacing, ?_, ?_, ?_⟩⟩
  all_goals
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp x, abs_le.mp y, abs_le.mp l,
      abs_le.mp u, abs_le.mp r, abs_le.mp v, nb]

include C tiny in
theorem contacts (hk : k ∈ Finset.Icc i j) :
    let T := triple tile d (g (k - 1)) (f k) (g k)
    T.Aligned η p (1 - p) ∧ (Contact.mk d (f k) (g (k - 1))).Valid tile η
      (T.xL (1 - p)) (p - 4 * η) ∧ (Contact.mk d (f k) (g k)).Valid tile η
      (T.xR p) (1 - p - 4 * η) := by
  have le := C.bounds.1
  have sr : ρ ≤ 1 / 10 := by linarith [C.narrow,C.small]
  apply row_contacts tile d C.trim (by linarith) tiny (by linarith [C.trim]) sr (by ring)
    (P.offsets hk).1 (P.offsets hk).2 _ (P.lower.tilt k hk) (P.upper.tilt k hk)
  exact (Finset.single_le_sum (f := fun m => (tile (g m)).inclination)
    (fun _ _ => UnitSquare.inclination_nonneg _) (previous hk)).trans P.extra

variable (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L)

def data (P : PairRows tile d a D t B ρ h p i j f g) (C : Accuracy τ ρ η κ)
    (tiny : 2 * B ≤ η / 64)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L) : Interface ℤ η p (1 - p) where
  indices := Finset.Icc i j
  tiles k := triple tile d (g (k - 1)) (f k) (g k)
  weight k := w (h + k - a)
  range _ _ := W.range _
  aligned _ hk := (P.contacts C tiny hk).1
  sign := 1
  unit := abs_one
  slopesAt k hk := by
    obtain ⟨h, left, right⟩ := P.contacts C tiny hk
    simp only [one_mul]
    exact ⟨h.segments.1.slope (left.disjoint hd), h.segments.2.slope (right.disjoint hd)⟩

include C tiny hd W in
theorem neighbors : (P.data C tiny hd W).Neighbors (Band.shift i j) L := by
  refine ⟨fun _ m => Band.forward m, fun _ m => Band.back m, ?_, fun _ m => P.band.increment W m⟩
  intro k hk nz
  change k ∈ Finset.Icc i j at hk
  rw [Band.prev hk, ite_eq_right (show k ≠ i from fun eq => by
    subst k; exact nz (P.band.first_zero W))]
  rfl

theorem samples {u v : ℝ} (left : u ≤ a + 1) (right : a + D - 1 ≤ v) (sm : 2 * B ≤ 1 / 640) :
    SampleRow (d.sectionTile ∘ tile ∘ g) (Finset.Icc i j) u v (t + 1 / 2) := by
  refine ⟨?_, fun k hk => by
    simpa only [Function.comp_apply, level_center] using P.upper.close k hk, ?_⟩
  · intro k hk
    simp only [Function.comp_apply, transverse_center]
    have m := P.band.bounds hk
    constructor <;> linarith [m.1,m.2,abs_le.mp (P.upper.sample k hk)]
  intro k hk
  simp only [Function.comp_apply, d.abs_sectionTile_angle]
  exact (P.upper.tilt k hk).trans (by linarith)

end PairRows

end SquarePacking.WastedSpace.SharpWaste.Charging
