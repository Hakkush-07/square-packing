module

public import SquarePacking.CubePacking.Asymptotics.JunctionCones

/-! # Classification of orthogonal octants at a three-dimensional junction -/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace Topology

namespace SquarePacking.HypercubePacking.Junction

theorem Parallel.trans {u v w : Space} (h : Parallel u v) (h' : Parallel v w) : Parallel u w := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Parallel]

theorem Parallel.inner_zero_right {u v w : Space} (h : Parallel v w) :
    ⟪u, v⟫ = 0 ↔ ⟪u, w⟫ = 0 := by
  rcases h with rfl | rfl <;> simp

theorem Parallel.inner_zero_left {u v w : Space} (h : Parallel u v) :
    ⟪u, w⟫ = 0 ↔ ⟪v, w⟫ = 0 := by
  rcases h with rfl | rfl <;> simp

private theorem parallel_iff_abs {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Parallel u v ↔ |⟪u, v⟫| = 1 := by
  rw [Parallel, abs_eq (by norm_num : (0 : ℝ) ≤ 1), inner_eq_one_iff_of_norm_eq_one hu hv,
    inner_eq_neg_one_iff_of_norm_eq_one hu hv]

/-- Among three nonzero signed components two have the same sign. -/
private theorem same_sign {f : Fin 3 → ℝ} (hf : ∀ i, f i ≠ 0) :
    ∃ i : Fin 3, ∃ s : ℝ, ∀ l, l ≠ i → 0 < s * f l := by
  rcases lt_or_gt_of_ne (hf 0) with h₀ | h₀ <;> rcases lt_or_gt_of_ne (hf 1) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hf 2) with h₂ | h₂
  · exact ⟨2, -1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨2, -1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨1, -1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨0, 1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨0, -1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨1, 1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨2, 1, by intro l hl; fin_cases l <;> simp_all⟩
  · exact ⟨2, 1, by intro l hl; fin_cases l <;> simp_all⟩

/-- Every normal of one octant is orthogonal to some normal of every other octant. -/
theorem Tiling.zero_coordinate {ι : Type*} [Finite ι] {B : ι → Frame} (T : Tiling B)
    (a b : ι) (j : Fin 3) : ∃ i, ⟪B a i, B b j⟫ = 0 := by
  by_contra! hn
  obtain ⟨i, s, hs⟩ := same_sign hn
  let v := B b j
  have hc : s • v ∈ cylinder (B a) i := by
    intro l hl
    rw [real_inner_smul_right]
    exact hs l hl
  obtain ⟨w, hw⟩ := exists_openOctant (B b)
  obtain ⟨t, ht, hmem⟩ := small_pos_step (s • v) w ((isOpen_cylinder (B a) i).mem_nhds hc)
  have hb : s • v + t • w ∈ cylinder (B b) j := by
    intro l hl
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (B b).inner_eq_zero hl,
      mul_zero, zero_add]
    exact mul_pos ht (hw l)
  have hp : ¬ Parallel (B a i) (B b j) := by
    intro he
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, l ≠ i := exists_ne i
    exact hn l (he.inner_zero_right.mp ((B a).inner_eq_zero hl))
  exact disjoint_left.mp (disjoint_cylinders T a b i j (hn i) hp) hmem hb

/-- Any two octants at an exact junction share an unoriented axis. -/
theorem Tiling.common_axis {ι : Type*} [Finite ι] {B : ι → Frame} (T : Tiling B)
    (a b : ι) : ∃ i j, Parallel (B a i) (B b j) := by
  let q : UnitCube 3 := ⟨0, (B b).repr.symm.trans (B a).repr⟩
  have he (i j) : q.heightRow i j = ⟪B a i, B b j⟫ := by
    rw [← q.faceNormal_apply]
    change (B a).repr ((B b).repr.symm (EuclideanSpace.single j 1)) i = _
    rw [(B b).repr_symm_single, (B a).repr_apply_apply]
  obtain ⟨i, j, h⟩ := q.common_axis_of_zero_in_each_normal (fun j => by
    simpa only [he] using T.zero_coordinate a b j)
  exact ⟨i, j, (parallel_iff_abs ((B a).norm_eq_one i) ((B b).norm_eq_one j)).mpr (he i j ▸ h)⟩

private theorem third : ∀ i j : Fin 3, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by decide

private theorem parallel_of_other_zero {b : Frame} {i : Fin 3} {u : Space} (hu : ‖u‖ = 1)
    (h : ∀ l, l ≠ i → ⟪b l, u⟫ = 0) : Parallel (b i) u := by
  apply (parallel_iff_abs (b.norm_eq_one i) hu).mpr
  have hs := b.sum_sq_inner_right u
  rw [Finset.sum_eq_single i, hu] at hs
  · nlinarith only [hs, sq_abs ⟪b i, u⟫, abs_nonneg ⟪b i, u⟫]
  · intro l _ hl
    simp [h l hl]
  · simp

private theorem axes_subset_of_two {A B : Frame} {i j k l : Fin 3}
    (hkl : k ≠ l) (h₁ : Parallel (A i) (B k)) (h₂ : Parallel (A j) (B l)) :
    axes A ⊆ axes B := by
  rintro v ⟨m, hv⟩
  by_cases hi : m = i
  · exact ⟨k, hv.trans (hi ▸ h₁)⟩
  by_cases hj : m = j
  · exact ⟨l, hv.trans (hj ▸ h₂)⟩
  obtain ⟨r, _, _, hr⟩ := third k l hkl
  refine ⟨r, hv.trans (parallel_of_other_zero (b := B) (A.norm_eq_one m) ?_).symm⟩
  intro t ht
  by_cases hk : t = k
  · subst t
    exact h₁.inner_zero_left.mp (A.inner_eq_zero (Ne.symm hi))
  by_cases hl : t = l
  · subst t
    exact h₂.inner_zero_left.mp (A.inner_eq_zero (Ne.symm hj))
  exact (ht (hr t hk hl)).elim

private theorem axes_eq_of_two {A B : Frame} {i j k l : Fin 3}
    (hij : i ≠ j) (hkl : k ≠ l) (h₁ : Parallel (A i) (B k)) (h₂ : Parallel (A j) (B l)) :
    axes A = axes B :=
  Subset.antisymm (axes_subset_of_two hkl h₁ h₂)
    (axes_subset_of_two hij h₁.symm h₂.symm)

private theorem transverse_oblique {A B : Frame} (hAB : axes A ≠ axes B)
    {i j k l : Fin 3} (h : Parallel (A i) (B j)) (hk : k ≠ i) (hl : l ≠ j) :
    ¬ Parallel (A k) (B l) ∧ ⟪A k, B l⟫ ≠ 0 := by
  constructor
  · exact fun h' => hAB (axes_eq_of_two hk.symm hl.symm h h')
  · intro hz
    obtain ⟨r, hrj, _, hr⟩ := third j l hl.symm
    apply hAB
    apply axes_eq_of_two hk.symm hrj.symm h
    apply Parallel.symm
    apply parallel_of_other_zero (A.norm_eq_one k)
    intro t ht
    by_cases htj : t = j
    · subst t
      exact h.inner_zero_left.mp (A.inner_eq_zero hk.symm)
    by_cases htl : t = l
    · subst t
      rwa [real_inner_comm]
    exact (ht (hr t htj htl)).elim

/-- Distinct frames can share a ray only with opposite signs into their octants. -/
theorem Tiling.opposite_of_distinct {ι : Type*} [Finite ι] {B : ι → Frame} (T : Tiling B)
    {a b : ι} (hab : axes (B a) ≠ axes (B b)) {i j : Fin 3}
    (h : Parallel (B a i) (B b j)) : B a i = -(B b j) := by
  rcases h with h | h
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i := exists_ne i
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, l ≠ j := exists_ne j
    obtain ⟨m, hmi, hmk, hM⟩ := third i k hk.symm
    obtain ⟨n, hnj, hnl, hN⟩ := third j l hl.symm
    have hsep := transverse_oblique hab (Or.inl h) hk hl
    have hob := (transverse_oblique hab (Or.inl h) hmi hnj).1
    have hcross : -1 < ⟪B a m, B b n⟫ := lt_of_le_of_ne
      (neg_one_le_real_inner_of_norm_eq_one ((B a).norm_eq_one m) ((B b).norm_eq_one n))
      (fun e => hob (Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one
        ((B a).norm_eq_one m) ((B b).norm_eq_one n)).mp e.symm)))
    let x := B a i + (B a m + B b n)
    have hix : 0 < ⟪B a i, x⟫ := by
      dsimp only [x]
      rw [inner_add_right, inner_add_right, (B a).inner_eq_one i, (B a).inner_eq_zero hmi.symm,
        h, (B b).inner_eq_zero hnj.symm]
      norm_num
    have ha : x ∈ cylinder (B a) k := by
      intro t ht
      by_cases he : t = i
      · simpa [he] using hix
      · rw [hM t he ht]
        dsimp only [x]
        rw [inner_add_right, inner_add_right, (B a).inner_eq_zero hmi, (B a).inner_eq_one]
        linarith
    have hb : x ∈ cylinder (B b) l := by
      intro t ht
      by_cases he : t = j
      · simpa only [he, ← h] using hix
      · rw [hN t he ht]
        dsimp only [x]
        rw [inner_add_right, inner_add_right, h, (B b).inner_eq_zero hnj, (B b).inner_eq_one,
          real_inner_comm (B a m) (B b n)]
        linarith
    exact disjoint_left.mp (disjoint_cylinders T a b k l hsep.2 hsep.1) ha hb
  · exact h

/-- The union of the octants with one orientation frame. -/
def frameRegion {ι : Type*} (B : ι → Frame) (A : Set Space) : Set Space :=
  ⋃ c : {c // axes (B c) = A}, closedOctant (B c.val)

private theorem region_closed {ι : Type*} [Finite ι] (B : ι → Frame) (A : Set Space) :
    IsClosed (frameRegion B A) := isClosed_iUnion_of_finite fun _ => isClosed_closedOctant _

private theorem Tiling.shared_by_all {ι : Type*} [Finite ι] {B : ι → Frame} (T : Tiling B)
    {a b : ι} (hab : axes (B a) ≠ axes (B b)) {i j : Fin 3}
    (h : Parallel (B a i) (B b j)) (c : ι) : B a i ∈ axes (B c) := by
  obtain ⟨k, m, h₁⟩ := T.common_axis a c
  obtain ⟨l, n, h₂⟩ := T.common_axis b c
  by_cases hk : k = i
  · exact ⟨m, hk ▸ h₁⟩
  by_cases hl : l = j
  · exact ⟨n, h.trans (hl ▸ h₂)⟩
  obtain ⟨hp, ho⟩ := transverse_oblique hab h hk hl
  exact ((axes_relation (b := B c) ⟨m, h₁⟩ ⟨n, h₂⟩).elim hp ho).elim

private theorem filling_halfspace {v : Space} (hv : ‖v‖ = 1) {A D : Set Space}
    (hA : IsClosed A) (ha : ∀ x ∈ A, 0 ≤ ⟪v, x⟫) (hd : ∀ x ∈ D, ⟪v, x⟫ ≤ 0)
    (hcover : ∀ x, x ∈ A ∨ x ∈ D) : A = {x | 0 ≤ ⟪v, x⟫} := by
  apply Subset.antisymm (fun x hx => ha x hx)
  intro x hx
  by_contra hmiss
  obtain ⟨t, ht, h⟩ := small_pos_step x v (hA.isOpen_compl.mem_nhds hmiss)
  have hn := hd _ ((hcover _).resolve_left h)
  rw [inner_add_right, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hv] at hn
  change 0 ≤ ⟪v, x⟫ at hx
  linarith

/-- The octants of an exact tiling use at most two frames. When there are two,
their cones fill the two opposite closed half-spaces perpendicular to a common axis. -/
theorem Tiling.classify {ι : Type*} [Finite ι] {B : ι → Frame} (T : Tiling B) (a : ι) :
    (∀ c, axes (B c) = axes (B a)) ∨
    ∃ b i, axes (B a) ≠ axes (B b) ∧ B a i ∈ axes (B b) ∧
      (∀ c, axes (B c) = axes (B a) ∨ axes (B c) = axes (B b)) ∧
      frameRegion B (axes (B a)) = {x | 0 ≤ ⟪B a i, x⟫} ∧
      frameRegion B (axes (B b)) = {x | ⟪B a i, x⟫ ≤ 0} := by
  classical
  by_cases hall : ∀ c, axes (B c) = axes (B a)
  · exact Or.inl hall
  push Not at hall
  obtain ⟨b, hba⟩ := hall
  have hab := Ne.symm hba
  obtain ⟨i, j, hij⟩ := T.common_axis a b
  have hopp := T.opposite_of_distinct hab hij
  have htwo (c) : axes (B c) = axes (B a) ∨ axes (B c) = axes (B b) := by
    by_contra! h
    obtain ⟨l, hl⟩ := T.shared_by_all hab hij c
    have he₁ := T.opposite_of_distinct (Ne.symm h.1) hl
    have he₂ := T.opposite_of_distinct (Ne.symm h.2) (hij.symm.trans hl)
    have hsame := he₁.trans he₂.symm
    have hz : ⟪B a i, B a i⟫ = -⟪B a i, B a i⟫ := by
      conv_lhs => rhs; rw [hopp, ← hsame]
      rw [inner_neg_right]
    norm_num at hz
  let A := frameRegion B (axes (B a))
  let D := frameRegion B (axes (B b))
  have cov (x) : x ∈ A ∨ x ∈ D := by
    obtain ⟨c, hc⟩ := T.covers x
    rcases htwo c with h | h
    · exact Or.inl (mem_iUnion.mpr ⟨⟨c, h⟩, hc⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨c, h⟩, hc⟩)
  have posA (x) (hx : x ∈ A) : 0 ≤ ⟪B a i, x⟫ := by
    obtain ⟨⟨c, he⟩, hc⟩ := mem_iUnion.mp hx
    obtain ⟨l, hl⟩ := T.shared_by_all hab hij c
    have hh := T.opposite_of_distinct (a := c) (b := b) (he ▸ hab) (hl.symm.trans hij)
    rw [show B a i = B c l from hopp.trans hh.symm]
    exact hc l
  have negD (x) (hx : x ∈ D) : ⟪B a i, x⟫ ≤ 0 := by
    obtain ⟨⟨c, he⟩, hc⟩ := mem_iUnion.mp hx
    obtain ⟨l, hl⟩ := T.shared_by_all hab hij c
    rw [T.opposite_of_distinct (a := a) (b := c) (he ▸ hab) hl, inner_neg_left]
    linarith only [hc l]
  refine Or.inr ⟨b, i, hab, ⟨j, hij⟩, htwo, ?_, ?_⟩
  · exact filling_halfspace ((B a).norm_eq_one i) (region_closed B _) posA negD cov
  · simpa only [inner_neg_left, neg_nonneg] using
      filling_halfspace (v := -(B a i)) (by simp) (region_closed B (axes (B b)))
        (fun x hx => by simpa using negD x hx) (fun x hx => by simpa using posA x hx)
        (fun x => (cov x).symm)

end SquarePacking.HypercubePacking.Junction
