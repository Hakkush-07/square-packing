module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stationary walls outside the board

A short piece meeting the board at its anchor stays within the
same padded transverse interval throughout its life.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}

theorem outside_velocity (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {x : ℝ} (out : x ≤ -1 ∨ L + 1 ≤ x) (t : ℝ) :
    d.sectionVelocity (capVelocity P.pinwheelCompletion δ) (x,t) = 0 := by
  let tile := P.pinwheelCompletion
  let p := d.physical (x,t)
  have hd := P.pinwheelCompletion_disjoint hl hl
  suffices h : capVelocity tile δ p = 0 by
    cases d <;>
      simpa [TransportDirection.sectionVelocity,TransportDirection.physical,p,tile] using h
  change (∫ z, tileField tile (slopeWeight δ ∘ tile) z * angleKernel (p - z)) = 0
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro z
  by_cases k : angleKernel (p - z) = 0
  · exact mul_eq_zero_of_right _ k
  apply mul_eq_zero_of_left
  by_cases a : ∃ i, z ∈ (tile i).openTile
  · obtain ⟨i,hi⟩ := a
    rw [tileField_of_mem tile hd _ hi,Function.comp_apply]
    have nz : (tile i).inclination = 0 := by
      by_contra hn
      have box := P.pinwheelCompletion_tilted i hn hi
      have m : (d.physical.symm z).1 ∈ Icc 0 L := by
        cases d
        · exact box.1
        exact box.2
      have near := (kernel_small k d).1
      unfold p at near
      rw [map_sub,LinearIsometryEquiv.symm_apply_apply,Prod.fst_sub,abs_le] at near
      rcases out with a | a <;> linarith [m.1,m.2]
    simpa only [nz,min_eq_left hp.le,mul_zero,abs_nonpos_iff] using
      slopeWeight_le_cap hp hs (tile i)
  exact tileField_of_outside tile _ (not_exists.mp a)

theorem fixed_wall (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    {x : ℝ} (out : x ≤ -1 ∨ L + 1 ≤ x) (t : ℝ) : F.position t x = x := by
  obtain ⟨_,_,flow⟩ := packing_flow
  have cv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  have k := wall_move F cv (f := fun _ => x) (fun u => by
    rw [outside_velocity hl hp hs out]
    exact hasDerivAt_const _ _) s t
  have eq : F.label (x,s) = x := by simpa [F.initial] using F.label_position s x
  rwa [move,eq] at k

theorem strip_padded (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {Q : Tube P.pinwheelCompletion δ} {B : ℝ} (pad : 1 ≤ B)
    (left : -B ≤ Q.a) (right : Q.b ≤ L + B) (t : ℝ) :
    strip Q t ⊆ Icc (-B) (L + B) := by
  apply Ioo_subset_Icc_self.trans
  apply Icc_subset_Icc
  · have k := (Q.F.strictMono_position t).monotone left
    rwa [fixed_wall hl hp hs _ (.inl (by linarith : -B ≤ -1))] at k
  have k := (Q.F.strictMono_position t).monotone right
  rwa [fixed_wall hl hp hs _ (.inr (by linarith : L + 1 ≤ L + B))] at k

end SquarePacking.WastedSpace.SharpWaste.Spans
