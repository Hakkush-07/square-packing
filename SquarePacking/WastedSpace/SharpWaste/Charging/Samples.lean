module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Prepare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Applying both local estimates in one tube

Use the original open working region for disjointness, and the
adjusted interval for variation. All samples that affect the mean
are interior to the original region.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

namespace Tube

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B H : ℝ}
    {Q : Tube tile δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

theorem speed (Q : Tube tile δ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (p : Point) :
    ‖Q.d.sectionVelocity (capVelocity tile δ) p‖ ≤ 2 * δ := by
  have h := ((field_regular hd hp hs).2.2 (Q.d.physical p)).2
  cases e : Q.d <;> rw [e] at h <;>
    simpa [TransportDirection.sectionVelocity,TransportDirection.physical] using h

variable (T : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (C : Accuracy τ ρ η κ)
    (reg : Z.region Q.d z = Q.region) (cent : Z.centers Q.d z = R.centers)
include T hd hp hs C reg cent

theorem Ready.active {t x : ℝ} (ht : t ∈ Icc R.first R.last)
    (out : outside R.centers t) (nz : Q.w x ≠ 0) :
    Active Z tile Q.d (Q.F.position t Q.a + x, t) ρ η := by
  have speed (p) := (Q.speed hd hp hs p).trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
  have m : x ∈ Icc 10 (Q.D - 10) := Classical.byContradiction fun h => nz (T.weight.zero x h)
  have a : t ∈ Icc (Q.l + 1) (Q.r - 2) :=
    ⟨T.start.trans ht.1,ht.2.trans T.stop⟩
  have room := T.room t ⟨by linarith [a.1],by linarith [a.2]⟩
  unfold width at room
  have b : Q.F.position t Q.a + x ∈ Icc (Q.F.position t Q.a + 5) (Q.F.position t Q.b - 5) :=
    ⟨by linarith [m.1],by linarith [m.2]⟩
  have site : SmoothSite Q.F Q.a Q.b Q.l Q.r R.centers (Q.F.position t Q.a + x, t) :=
    ⟨a,b,out⟩
  refine ⟨⟨z,?_,by rwa [cent]⟩,?_,fun _ _ l h e =>
    site.extreme speed T.slabs l h e C.split⟩
  · rw [reg]
    exact ⟨by dsimp; linarith [a.1],by dsimp; linarith [a.2],
      by dsimp; linarith [b.1],by dsimp; linarith [b.2]⟩
  rintro y hy i ⟨u,hu,h⟩
  change |u - t| ≤ 1 / 100 at hu
  change y ∈ side (Q.F.position t Q.a + x) at hy
  have lip (c) : |Q.F.position u c - Q.F.position t c| ≤ 1 / 100 := by
    have l := (Q.F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul u t
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at l
    exact l.trans hu
  apply T.flat (y, u)
  · exact ⟨⟨by dsimp; linarith [a.1,abs_le.mp hu],by dsimp; linarith [a.2,abs_le.mp hu]⟩,
      ⟨by dsimp; linarith [b.1,hy.1,abs_le.mp (lip Q.a)],
       by dsimp; linarith [b.2,hy.2,abs_le.mp (lip Q.b)]⟩⟩
  rw [Q.d.closedTile_sectionTile]
  exact (tile i).openTile_subset_closedTile h

theorem Ready.piece {t : ℝ} (ht : t ∈ R.kept) :
    ∃ (D : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact ι), D.t = t ∧
      D.variation = Q.slabValue t ∧ Assigned Z tile Q.d z D K := by
  obtain ⟨m,u⟩ := included_mem ht
  obtain ⟨i,j,σ,seed,runs⟩ := T.cont t m
  have inside : t ∈ Icc R.first R.last := u ⟨by linarith,by linarith⟩
  have a := T.start.trans inside.1
  have b := inside.2.trans T.stop
  have next : t + 1 / 2 ∈ Icc Q.l Q.r := ⟨by linarith,by linarith⟩
  have room := T.room t ⟨by linarith,by linarith⟩
  unfold width at room
  obtain ⟨q,unit,fit⟩ := T.phase _ next
  exact supply Q.F hd (fun p => (Q.speed hd hp hs p).trans
    (by linarith [Real.pi_le_four])) reg (by rwa [cent]) ⟨a,by linarith⟩ C
    T.weight hp.le hs T.capped T.tiny T.wide (by linarith) T.floor T.contract
    T.accuracy seed runs (T.slow _ next) unit fit

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
