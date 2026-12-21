module

public import SquarePacking.CubePacking.Sixteen.Six

/-! # Three assignments to an isolated available corner are impossible -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open TwentyTwo Nineteen Finset
set_option linter.concreteInstances false

variable {t : UnitCube}

private theorem transverse_lower (C : Chart t) (hq : t.closedTile ⊆ container 3)
    (nf : ∀ f, ¬Seventeen.onFace t f) (ht : ¬tripleAt t C.v) :
    37 / 100 ≤ C.x ∧ 27 / 100 ≤ C.y := by
  have o := C.ordered hq
  have hm : ¬Inside C.matrix (C.x - 1 / 2) C.y C.z := fun h => nf _ (C.on_face h)
  rcases le_total (1 / 2) C.x with hx | hx
  · refine ⟨by linarith, ?_⟩
    by_contra! hy
    nlinarith only [o.miss_disk hx hm, pow_le_pow_left₀ o.pos o.zy 2,
      pow_le_pow_left₀ (o.pos.trans o.zy) hy.le 2]
  obtain ⟨hy, hh⟩ := o.inner_bounds hx hm
  refine ⟨?_, by linarith⟩
  by_contra! small
  have hz : 3 / 10 ≤ C.z := by
    by_contra! h
    nlinarith only [hh, hy, o.yx, small, pow_le_pow_left₀ o.pos h.le 2,
      mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (o.yx.trans small.le))]
  apply ht
  intro j
  have bounds (k) : radial C.v (shifted C.v j) k ∈ Set.Icc (1/2 : ℝ) (3/5) := by
    rw [radial_shift]
    split <;> constructor <;> norm_num
  apply C.mem
  apply inside_ball o.frame
  have low (a b : ℝ) (lo : 1/3 ≤ a) (hi : a ≤ 1/2) (hb : b ∈ Set.Icc (1/2 : ℝ) (3/5)) :
      (a - b)^2 ≤ (4/15 : ℝ)^2 := sq_within (by linarith [hb.2]) (by linarith [hb.1])
  linarith only [low _ _ (hy.le.trans o.yx) hx (bounds (C.p 0)),
    low _ _ hy.le (o.yx.trans hx) (bounds (C.p 1)),
    sq_within (x := C.z - radial C.v (shifted C.v j) (C.p 2)) (r := 3/10)
      (by linarith [(bounds (C.p 2)).2]) (by linarith [o.zy, o.yx, (bounds (C.p 2)).1])]

private theorem wrong_sign (C : Chart t) {w j} (h : shifted w j ∈ t.closedTile)
    {k : Direction} (diff : C.v.val.testBit k.val ≠ w.val.testBit k.val) :
    radial C.v t.center k + (if k = j then 1 / 2 else 3 / 5) < 87 / 100 := by
  have r := (single_le_sum (f := fun i =>
    (radial C.v t.center i - radial C.v (shifted w j) i)^2)
    (fun i _ => sq_nonneg _) (mem_univ k)).trans (radial_radius h C.v)
  have bad : radial C.v (shifted w j) k = -(if k = j then 1 / 2 else 3 / 5) := by
    simp only [radial, shifted, sign]
    cases a : C.v.val.testBit k.val <;> cases b : w.val.testBit k.val <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] <;> ring
  rw [bad, sub_neg_eq_add] at r
  by_contra! hn
  nlinarith only [r, pow_le_pow_left₀ (by norm_num) hn 2]

private theorem signs : ∀ (v w : Vertex) (a b c : Direction),
    a ≠ b → a ≠ c → b ≠ c → w ≠ v → (∀ k, w ≠ other v k) →
    v.val.testBit a.val = w.val.testBit a.val →
    v.val.testBit b.val ≠ w.val.testBit b.val ∧ w = other (other v b) c := by
  decide +kernel

/-- Besides its own mark the tile can have at most one more. The first
sign is fixed by the radius. The only possible different vertex flips
both remaining signs, and its shift must use the second coordinate. -/
private theorem isolated_light (C : Chart t) (hq : t.closedTile ⊆ container 3)
    (nf : ∀ f, ¬Seventeen.onFace t f) {v} (hv : v = C.v ∨ v = other C.v (C.p 2))
    (miss : ∀ j, j ≠ C.p 2 → shifted v j ∉ t.closedTile)
    (closed : ∀ k j, shifted (other v k) j ∉ t.closedTile) :
    (light t).card ≤ 2 := by
  have nt : ¬tripleAt t C.v := by
    intro h
    rcases hv with rfl | rfl
    · exact miss (C.p 0) (C.p.injective.ne (by decide)) (h _)
    have inv : ∀ v i, other (other v i) i = v := by decide +kernel
    exact closed (C.p 2) 0 (by rw [inv]; exact h _)
  obtain ⟨hx, hy⟩ := transverse_lower C hq nf nt
  have same (i : Direction) (hi : i ≠ 2) :
      v.val.testBit (C.p i).val = C.v.val.testBit (C.p i).val := by
    rcases hv with rfl | rfl
    · rfl
    exact (show ∀ v i j, j ≠ i → (other v i).val.testBit j.val = v.val.testBit j.val
      by decide +kernel) _ _ _ (C.p.injective.ne hi)
  let w := other (other v (C.p 1)) (C.p 2)
  have sub : light t ⊆ ({.inr (v, C.p 2), .inr (w, C.p 1)} : Finset Light) := by
    rintro (f | ⟨u,j⟩) hit
    · exact (nf f (mem_light.mp hit)).elim
    have h : shifted u j ∈ t.closedTile := mem_light.mp hit
    rw [mem_insert, mem_singleton]
    by_cases eq : u = v
    · subst u
      exact .inl (by rw [show j = C.p 2 from by_contra fun ne => miss j ne h])
    have fixed : v.val.testBit (C.p 0).val = u.val.testBit (C.p 0).val := by
      rw [same 0 (by decide)]
      by_contra ne
      have := wrong_sign C h ne
      unfold Chart.x at hx
      split at this <;> linarith
    obtain ⟨diff, rfl⟩ := signs v u (C.p 0) (C.p 1) (C.p 2)
      (C.p.injective.ne (by decide)) (C.p.injective.ne (by decide))
      (C.p.injective.ne (by decide)) eq (fun k e => closed k j (e ▸ h)) fixed
    rw [same 1 (by decide)] at diff
    have bound := wrong_sign C h diff
    by_cases e : C.p 1 = j
    · exact .inr (by rw [← e])
    rw [ite_eq_right e] at bound
    unfold Chart.y at hy
    linarith
  exact (card_le_card sub).trans (by simp)

private theorem location_id (v i) : location front (.inr (v, i)) = shifted v i := by
  have idv : ∀ v, cornerAt front v = v := by decide +kernel
  have idi : ∀ i, permute front i = i := by decide +kernel
  simp [location, idv, idi]

private theorem Leading.isolated {v i} (h : Leading t v i) (hq : t.closedTile ⊆ container 3)
    (nf : ∀ f, ¬Seventeen.onFace t f) (hit : shifted v i ∈ t.closedTile)
    (mid : edgePoint (edge v i) ∈ t.closedTile)
    (miss : ∀ j, j ≠ i → shifted v j ∉ t.closedTile)
    (closed : ∀ k j, shifted (other v k) j ∉ t.closedTile) :
    (light t).card ≤ 2 ∧ represents t front (.inr (v, i)) := by
  rcases h with h | ⟨C, rfl, hv⟩
  · obtain ⟨j, hj⟩ := (show ∀ i : Direction, ∃ j, j ≠ i by decide +kernel) i
    exact (miss j hj (h j)).elim
  have idv : ∀ v, cornerAt front v = v := by decide +kernel
  have idi : ∀ i, permute front i = i := by decide +kernel
  have ide : ∀ e, edgeAt front e = e := by decide +kernel
  refine ⟨isolated_light C hq nf hv miss closed, by rwa [location_id],
    by rwa [Seventeen.midpoint, ide], nf, ?_⟩
  intro j hj
  rw [idi, idi, idv]
  change _ ≤ radial v t.center j
  have eq : radial v t.center j = radial C.v t.center j := by
    rcases hv with rfl | rfl
    · rfl
    have same : ∀ v i j, j ≠ i → (other v i).val.testBit j.val = v.val.testBit j.val :=
      by decide +kernel
    simp only [radial, sign, same _ _ _ hj]
  rw [eq, ← C.positive]
  obtain ⟨k, rfl⟩ := C.p.surjective j
  exact C.sorted (by fin_cases k <;> decide : k ≤ 2)

namespace SixMiss.Directions

variable {q : Tiles} {S : SixMiss q} (D : S.Directions)

def NoFull : Prop := ∀ v, (∀ k, other v k ∉ S.free) →
  ¬∀ j, ∃ a, D.target a = v ∧ D.axis a = j

/-- The three other endpoints supply the missing patches and shifts. Each
of the three incoming edges therefore satisfies the motion dichotomy. -/
theorem no_full [Transverse.Cover] [Patch.Oblique.Certificate] [Patch.Triangle.Cover]
    (P : Position q) (motion : MotionTest) : D.NoFull := by
  classical
  intro v isolated incoming
  choose a ht hi using incoming
  have active (i) : (a i).val ∉ misses q :=
    mem_compl.mp (mem_filter.mp (a i).property).1
  have hd : Pairwise fun i j => Disjoint (q (a i)).closedTile (q (a j)).closedTile := by
    intro i j ne
    apply P.apart
    intro eq
    exact ne ((hi i).symm.trans ((congrArg D.axis (Subtype.ext eq)).trans (hi j)))
  have ends (i) : shifted v i ∈ (q (a i)).closedTile := by
    simpa only [ht i, hi i] using D.shift (a i)
  apply two_motions (q := fun i => q (a i)) (s := front) (v := v) hd
    (fun i => by rw [location_id]; exact ends i)
  intro i
  have lead : Leading (q (a i)) v i := by simpa only [ht i, hi i] using D.leading (a i)
  have mid : edgePoint (edge v i) ∈ (q (a i)).closedTile := by
    simpa only [ht i, hi i] using D.mid (a i)
  have nf (f) : ¬Seventeen.onFace (q (a i)) f := by
    intro h
    have hf : f ∈ faceHits (q (a i)) := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [(mem_filter.mp (a i).property).2] at hf
  have miss (j) (ne : j ≠ i) : shifted v j ∉ (q (a i)).closedTile :=
    fun h => Set.disjoint_left.mp (hd ne) (ends j) h
  obtain ⟨hl, rep⟩ := lead.isolated (P.contained _) nf (ends i) mid miss
    (fun k _ h => isolated k (S.available P (active i) h))
  apply probes_or_motion motion (P.contained _) hl rep
    (fun j ne => by rw [location_id]; exact miss j ne.symm)
  have busy : some (other v i) ∈ univ.image S.slots := by
    by_contra h
    exact isolated i (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨b, _, hb⟩ := mem_image.mp busy
  have hs := S.hit b
  rw [hb] at hs
  rw [show ∀ v, cornerAt front v = v by decide +kernel]
  exact (P.apart (show (a i).val ≠ b.val from fun eq => active i (eq.symm ▸ b.property))).mono_right
    (patch_subset (P.contained b) (mem_filter.mp b.property).2 hs.2)

end SixMiss.Directions

end SquarePacking.CubePacking.Sixteen
