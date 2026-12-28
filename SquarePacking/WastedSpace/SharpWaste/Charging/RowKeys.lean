module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Assigned
public import SquarePacking.WastedSpace.SharpWaste.Charging.RowAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact keys of a selected pair of rows
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {A : Finset ι} {a b t B ρ h p D M L η δ : ℝ} {i j k : ℤ}
    {f g : ℤ → ι} {w : ℝ → ℝ}

namespace PairRows

variable (P : PairRows tile d a D t B ρ h p i j f g)
    {τ κ : ℝ} (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L)

def key (d : TransportDirection) (f g : ℤ → ι) (x : ℤ × Bool) : Contact ι :=
  ⟨d, f x.1, g (if x.2 then x.1 - 1 else x.1)⟩

include P

theorem keys_once (small : 2 * B ≤ 1 / 640) :
    Set.InjOn (key d f g)
      (↑(Finset.Icc i j ×ˢ (Finset.univ : Finset Bool) : Finset (ℤ × Bool))) := by
  rintro ⟨k,u⟩ hk ⟨m,v⟩ hm eq
  have x := (Finset.mem_product.mp hk).1
  have y := (Finset.mem_product.mp hm).1
  obtain rfl : k = m := P.lower.once x y (congrArg Contact.lower eq)
  have ne : g (k - 1) ≠ g k := by
    have l := (P.high _ (previous x)).1
    have r := (P.high _ (Finset.Icc_subset_Icc (by omega) le_rfl x)).1
    intro e
    rw [e] at l
    push_cast at l
    linarith [abs_le.mp l, abs_le.mp r]
  have e := congrArg Contact.upper eq
  cases u <;> cases v <;> simp [key,ne,ne.symm] at e ⊢

include C tiny hd W

theorem assigned {α : Type*} {Z : Windows α} {z : α} {Q : Piece ℤ η ρ κ}
    (hp : Q.p = p) (hq : Q.q = 1 - p)
    (hi : Q.rows.indices = Finset.Icc i j)
    (tiles : Q.rows.tiles = (P.data C tiny hd W).tiles)
    (use : ∀ x ∈ slabSlots Q, SlabUse Z tile (key d f g x) z Q.t) :
    Assigned Z tile d z Q (key d f g) := by
  refine ⟨?_, fun _ => rfl, fun x => by rw [tiles]; rfl, ?_, use, ?_⟩
  · rw [slabSlots,hi]
    exact P.keys_once (by linarith [C.bounds.1,C.small,C.narrow])
  · rintro ⟨m,v⟩
    cases v <;> simp [Piece.neighbor,tiles,data,triple,key,Contact.high]
  rintro ⟨m,v⟩ hx
  rw [slabSlots,hi] at hx
  have c := P.contacts C tiny (Finset.mem_product.mp hx).1
  unfold Piece.mid Piece.width
  rw [tiles,hp,hq]
  cases v
  · exact c.2.2
  · exact c.2.1

end PairRows

end SquarePacking.WastedSpace.SharpWaste.Charging
