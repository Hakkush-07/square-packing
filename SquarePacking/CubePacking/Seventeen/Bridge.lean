module

public import SquarePacking.CubePacking.Seventeen.Relay
public import SquarePacking.CubePacking.Seventeen.Extend

/-! # Applying the local geometric tests to the twelve edge owners -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

theorem convex_tile (q : UnitCube) : Convex ℝ q.closedTile := by
  let g := AffineMap.id ℝ Point3 - AffineMap.const ℝ Point3 q.center
  let f := (UnitCube.frame q).toLinearEquiv.toLinearMap.toAffineMap.comp g
  exact Convex.affine_preimage f (convex_Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2))

namespace Owners

open Atom

variable {P : Room} {D : Diagram P false} (O : Owners D)

private theorem diff {v u : Vertex} {i j : Direction} (hne : i ≠ j) : edge v i ≠ edge u j :=
  fun he => hne ((edges_distinct _ _ _ _).mp he).1

private theorem apartOff (e : Edge) (t : ↥P.off) :
    Disjoint (O.tile e).closedTile (P.tile t).closedTile := by
  have ne : O.owner e ≠ t.val := fun he => Finset.mem_compl.mp (O.active e) (he.symm ▸ t.property)
  exact P.apart ne

private theorem avoids {e g : Edge} (ne : e ≠ g) (hg : wings D.view g (O.tile g)) :
    avoidsWings D.view g (O.tile e) :=
  fun f hf t r ht hr hp => Set.disjoint_left.mp (O.apart ne) hp (hg f hf t r ht hr)

private theorem has_tip [Orientation.Cover]
    (h : CornerPatch) {v i} (a : O.aims v i) (hn : ¬ D.free (other v i)) :
    tip D.view v i (O.tile (edge v i)) :=
  ⟨P.inside _, O.only _, a.1, a.2, D.avoids_patch h (O.active _) hn⟩

theorem split_corner (h : CornerPatch) (motion : MotionTest) (v : Vertex) (a : ∀ i, O.aims v i) :
    ∃ i, D.free (other v i) := by
  by_contra! hn
  apply two_motions (s := D.view) (v := v) (q := fun i => O.tile (edge v i))
  · intro i j hij
    exact O.apart (diff hij)
  · exact fun i => (a i).1.1
  intro i
  have hp := D.avoids_patch h (O.active (edge v i)) (hn i)
  obtain ⟨hw, hl | hb⟩ := (a i).1.2.2.1
  · exact .inr (motion _ _ _ _ (P.inside _) hw hl (a i).1.1 hp)
  · exact .inl (fun j ne => hb hp j ne _ (by simp))

private theorem reach [Orientation.Cover] [Patch.Oblique.Certificate]
    (h : CornerPatch) (G : FiveGeometry) (v : Vertex) (i j : Direction)
    (hij : i ≠ j) (a : O.aims v i) (hn : ¬ D.free (other v i)) (hblock : excluded D (other v i) j) :
    beyond D.view v (third i j) ∈ (O.tile (edge v i)).closedTile := by
  have tip := O.has_tip h a hn
  rcases a.1.2.2.1.2 with hl | hb
  · obtain ⟨t, ht, hp⟩ := D.covered h hn
    have atCorner := D.hit t
    rw [ht] at atCorner
    have extra := extendCorner _ _ j _ (P.inside t) (P.mem_off.mp t.property)
      atCorner (hblock t ht)
    exact G.cross _ _ _ _ _ hij tip hl ((O.apartOff _ t).mono_right
      (convexHull_min (Set.insert_subset extra hp) (convex_tile _)))
  · have ne : ∀ i j, i ≠ j → i ≠ third i j := by decide +kernel
    exact hb tip.2.2.2.2 _ (ne i j hij) _ (by simp)

theorem cross_pair [Orientation.Cover] [Patch.Oblique.Certificate]
    (h : CornerPatch) (G : FiveGeometry) (v : Vertex) (i j : Direction)
    (hij : i ≠ j) (a : O.aims v i) (b : O.aims v j)
    (hn : ¬ D.free (other v i)) (hm : ¬ D.free (other v j))
    (p : excluded D (other v i) j) (q : excluded D (other v j) i) : False := by
  have h₁ := O.reach h G v i j hij a hn p
  have h₂ := O.reach h G v j i hij.symm b hm q
  have he : ∀ i j, third i j = third j i := by decide +kernel
  rw [he j i] at h₂
  exact Set.disjoint_left.mp (O.apart (diff (v := v) (u := v) hij)) h₁ h₂

private theorem preparation [Orientation.Cover]
    (h : CornerPatch) (v : Vertex) (i j : Direction) (hij : i ≠ j)
    (b : O.assignedTo (edge v i) (side v (third i j))) (hv : ¬ D.free v)
    (hu : ¬ D.free (other v i))
    (d : wings D.view (edge (other v j) i) (O.tile (edge (other v j) i))) :
    faceCase D.view v i j (O.tile (edge v i)) := by
  have hop : ∀ v i j, i ≠ j → edge v i ≠ edge (other v j) i := by decide +kernel
  exact ⟨P.inside _, O.only _, b, D.avoids_patch h (O.active _) hv,
    D.avoids_patch h (O.active _) hu, O.avoids (hop _ _ _ hij) d⟩

theorem near_relay [Orientation.Cover]
    (h : CornerPatch) (G : FiveGeometry) (v : Vertex) (i j : Direction) (hij : i ≠ j)
    (b : O.assignedTo (edge v i) (side v (third i j))) (hv : ¬ D.free v)
    (hu : ¬ D.free (other v i))
    (d : wings D.view (edge (other v j) i) (O.tile (edge (other v j) i)))
    (n : wings D.view (edge v j) (O.tile (edge v j))) : O.guards v i :=
  G.near D.view v i j _ hij (O.preparation h v i j hij b hv hu d) (O.avoids (diff hij) n)

theorem far_relay [Orientation.Cover]
    (h : CornerPatch) (G : FiveGeometry) (v : Vertex) (i j : Direction) (hij : i ≠ j)
    (b : O.assignedTo (edge v i) (side v (third i j))) (hv : ¬ D.free v)
    (hu : ¬ D.free (other v i))
    (d : wings D.view (edge (other v j) i) (O.tile (edge (other v j) i)))
    (f : O.guards (other v i) j) : excluded D v i := by
  intro t ht
  have hp := D.hit t
  rw [ht] at hp
  have he : fifth D.view (other v i) j ∉ (O.tile (edge v i)).closedTile :=
    fun hx => Set.disjoint_left.mp (O.apart (diff (v := v) (u := other v i) hij)) hx f
  intro hx
  apply G.far D.view v i j _ hij (O.preparation h v i j hij b hv hu d) he
  have hc := h _ _ (P.inside t) (P.mem_off.mp t.property) hp.2 hp.1
  exact (O.apartOff _ t).mono_right (convexHull_min (Set.insert_subset hx hc) (convex_tile _))

theorem two_face [Orientation.Cover] (G : FiveGeometry) (v : Vertex) (i j : Direction)
    (hij : i ≠ j) (hl : (light (O.tile (edge v i))).card = 2)
    (hx : onFace (O.tile (edge v i)) (faceAt D.view (side v (third i j))))
    (hn : wings D.view (edge v j) (O.tile (edge v j))) :
    ¬onFace (O.tile (edge v i)) (faceAt D.view (side v i)) ∧
      (O.assignedTo (edge (other v i) j) (side (other v i) i) →
        ¬onFace (O.tile (edge v i)) (faceAt D.view (side (other v j) j))) := by
  have he := G.eff D.view v i j _ hij (P.inside _) (O.only _) hl hx (O.avoids (diff hij) hn)
  refine ⟨he.1, fun hb => he.2 ?_⟩
  apply (O.apart (diff (v := v) (u := other v i) hij)).mono_right
  exact convexHull_min (Set.pair_subset_iff.mpr ⟨O.hits _, hb.1⟩) (convex_tile _)

end Owners
end SquarePacking.CubePacking.Seventeen
