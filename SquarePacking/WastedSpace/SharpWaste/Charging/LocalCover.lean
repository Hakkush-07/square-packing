module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rectangle tests from area and inclination

Each test uses only the holes in a single fixed box. Reversing
the axes will let the same argument control both kinds of pitch.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {G : ι → Prop} {h : ℝ}

theorem packing_patch {tile : ι → UnitSquare} (z : Point)
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (nh : 0 ≤ h)
    (angle : ∀ i, ∀ p ∈ box z 3, p ∈ (tile i).closedTile → (tile i).inclination ≤ h)
    (holes : volume (box z 3 ∩ (⋃ i, (tile i).closedTile)ᶜ) ≤ ENNReal.ofReal h) :
    Patch (fun i => (tile i).center.1 - z.1) (fun i => (tile i).center.2 - z.2)
      (fun i => (tile i).inclination ≤ h) h := by
  refine ⟨nh, ?_, ?_⟩
  · intro i j hi hj ne
    simp only [sub_sub_sub_cancel_right]
    exact tile_separation hi hj (dis ne)
  intro a b c d l ab r u cd v big
  let R := Ioo (z.1 + a) (z.1 + b) ×ˢ Ioo (z.2 + c) (z.2 + d)
  have sub : R ⊆ box z 3 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  obtain ⟨p, hp, i, hi⟩ : ∃ p ∈ R, ∃ i, p ∈ (tile i).closedTile := by
    by_contra! miss
    have m : volume R ≤ ENNReal.ofReal h :=
      (measure_mono (show R ⊆ box z 3 ∩ (⋃ i, (tile i).closedTile)ᶜ from fun p hp =>
        ⟨sub hp, fun w => let ⟨i, hi⟩ := mem_iUnion.mp w; miss p hp i hi⟩)).trans holes
    unfold R at m
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr ab.le)] at m
    exact big.not_ge ((ENNReal.ofReal_le_ofReal_iff nh).mp m)
  have low := angle i p (sub hp) hi
  obtain ⟨x, y⟩ := tile_extent low hi
  exact ⟨i, low, ⟨by linarith [hp.1.1, (abs_le.mp x).2], by linarith [hp.1.2, (abs_le.mp x).1]⟩,
    ⟨by linarith [hp.2.1, (abs_le.mp y).2], by linarith [hp.2.2, (abs_le.mp y).1]⟩⟩

theorem Patch.swap (P : Patch X Y G h) : Patch Y X G h := by
  refine ⟨P.nonneg, fun i j ne => (P.sep i j ne).symm, ?_⟩
  intro a b c d l ab r u cd v big
  obtain ⟨i, g, x, y⟩ := P.fill c d a b u cd v l ab r (by rwa [mul_comm])
  exact ⟨i, g, y, x⟩

theorem Patch.flip (P : Patch X Y G h) : Patch X (fun i => -Y i) G h := by
  refine ⟨P.nonneg, ?_, ?_⟩
  · intro i j a b ne
    rw [neg_sub_neg, abs_sub_comm (Y i)]
    exact P.sep a b ne
  intro a b c d l ab r u cd v big
  obtain ⟨i, g, x, y⟩ := P.fill a b (-d) (-c) l ab r (by linarith) (by linarith)
    (by linarith) (by rwa [neg_sub_neg])
  exact ⟨i, g, x, ⟨by linarith [y.2], by linarith [y.1]⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
