module

public import SquarePacking.CubePacking.Sixteen.Position
public import SquarePacking.CubePacking.SideThree.Transverse
public import SquarePacking.CubePacking.SideThree.Patch

/-! # Saturation of the light budget excludes seven midpoint-free tiles -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset
set_option linter.concreteInstances false

private abbrev front : View := (0, 0)

private theorem original : ∀ v, cornerAt front v = v := by decide +kernel

private theorem loc (p : Light) : location front p = lightPoint p := by
  rcases p with f | ⟨v, i⟩
  · have e : ∀ f, faceAt front f = f := by decide +kernel
    simp [location, lightPoint, e]
  · have e : ∀ i, permute front i = i := by decide +kernel
    simp [location, lightPoint, original, e]

variable {q : Tiles}

theorem Position.unique (P : Position q) {x i j} (hi : x ∈ (q i).closedTile)
    (hj : x ∈ (q j).closedTile) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (P.apart ne) hi hj

variable [Orientation.Cover] (P : Position q) (seven : (misses q).card = 7)
include P seven

private theorem saturated (i) :
    (light (q i)).card = 1 + if i ∈ misses q then 2 else 0 := by
  have h := P.budgets.light
  have hi := single_le_sum (f := extra q) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold extra at hi h
  split
  · rename_i hmem
    simp only [hmem, ↓reduceIte] at hi
    have := three_light _ (P.contained i) (mem_filter.mp hmem).2
    omega
  · rename_i hn
    simp only [hn, ↓reduceIte] at hi
    have := card_pos.mpr (light_hit _ (P.contained i))
    omega

private theorem hit_all (p : Light) : ∃ i, p ∈ light (q i) := by
  have size := card_hit_union P.apart (fun i => light (q i)) lightPoint
    (fun _ _ => mem_light.mp)
  simp_rw [saturated P seven, sum_add_distrib] at size
  have hall : univ.biUnion (fun i => light (q i)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, light_count, size]
    simp [seven]
  simpa using mem_biUnion.mp (hall.symm ▸ mem_univ p :
    p ∈ univ.biUnion (fun i => light (q i)))

private theorem single {i} (hi : i ∉ misses q) {p r : Light}
    (hp : p ∈ light (q i)) (hr : r ∈ light (q i)) : p = r := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (light (q i)).card = 1 by
    simp [saturated P seven i, hi])
  exact (mem_singleton.mp (ha ▸ hp : p ∈ ({a} : Finset Light))).trans
    (mem_singleton.mp (ha ▸ hr : r ∈ ({a} : Finset Light))).symm

/-- At a vacant corner each shifted mark has its own active representative.
At an occupied corner the entire patch belongs to a midpoint-free tile. -/
theorem Position.no_seven [Transverse.Cover] [Patch.Oblique.Certificate]
    [Patch.Triangle.Cover] (motion : MotionTest) : False := by
  choose tag ht using fun i : ↥(misses q) =>
    classify (q i) (P.contained i) (mem_filter.mp i.property).2
  let free (v : Vertex) := ∀ i, tag i ≠ some v
  have vacant : ∃ v, free v := by
    by_contra! hf
    unfold free at hf
    push Not at hf
    choose g h using hf
    have inj : Function.Injective g := by
      intro v w eq
      exact Option.some.inj ((h v).symm.trans ((congrArg tag eq).trans (h w)))
    have := Fintype.card_le_of_injective g inj
    simp [Vertex, seven] at this
  have active (v) (hv : free v) (i) :
      ∃ a, a ∉ misses q ∧ represents (q a) front (.inr (v, i)) := by
    obtain ⟨a, ha⟩ := hit_all P seven (.inr (v, i))
    have hn : a ∉ misses q := by
      intro hm
      obtain ⟨A, sub, size, supp⟩ := (ht ⟨a, hm⟩).support
      have e : A = light (q a) := eq_of_subset_of_card_le sub (by
        rw [size, saturated P seven]; simp [hm])
      exact hv _ (supp v i (e.symm ▸ ha))
    obtain ⟨p, hp⟩ := natural_pair (q a) front (P.contained a)
      (by simp [saturated P seven, hn])
    have eq := single P seven hn (mem_light.mpr ((loc p) ▸ hp.1)) ha
    exact ⟨a, hn, eq ▸ hp⟩
  obtain ⟨v, hv⟩ := vacant
  choose a ha rep using active v hv
  have atShift (i) : Sum.inr (v, i) ∈ light (q (a i)) :=
    mem_light.mpr ((loc _) ▸ (rep i).1)
  have hd : Pairwise fun i j => Disjoint (q (a i)).closedTile (q (a j)).closedTile := by
    intro i j ne
    apply P.apart
    intro e
    exact ne (congrArg Prod.snd (Sum.inr.inj (single P seven (ha i) (atShift i)
      (e.symm ▸ atShift j))))
  apply two_motions (q := fun i => q (a i)) hd (s := front) (v := v) (fun i => (rep i).1)
  intro i
  apply probes_or_motion motion (P.contained _) (by simp [saturated P seven, ha]) (rep i)
    (fun j ne hw => Set.disjoint_left.mp (hd ne) hw (rep j).1)
  have otherBusy : ¬free (other v i) := by
    intro hf
    obtain ⟨b, _, hb⟩ := active _ hf i
    have hmid := hb.2.1
    rw [edge_other] at hmid
    have e := P.unique (rep i).2.1 hmid
    have hshift : Sum.inr (other v i, i) ∈ light (q b) := mem_light.mpr ((loc _) ▸ hb.1)
    have eq := congrArg Prod.fst (Sum.inr.inj
      (single P seven (ha i) (atShift i) (e.symm ▸ hshift)))
    exact (show ∀ v i, v ≠ other v i by decide +kernel) _ _ eq
  unfold free at otherBusy
  push Not at otherBusy
  obtain ⟨b, hb⟩ := otherBusy
  have hs := ht b
  rw [hb] at hs
  rw [original]
  exact (P.apart (show a i ≠ b.val from fun eq => ha i (eq.symm ▸ b.property))).mono_right
    (patch_subset (P.contained b) (mem_filter.mp b.property).2 hs.2)


end SquarePacking.CubePacking.Sixteen
