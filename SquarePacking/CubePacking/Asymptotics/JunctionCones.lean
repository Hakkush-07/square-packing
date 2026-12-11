module

public import SquarePacking.CubePacking.Asymptotics.FaceMatching
import Mathlib.Topology.Baire.Lemmas

/-! # The axes of a finite tiling by orthogonal octants

An octant is given by its three inward unit vectors. Across the plane perpendicular
to an axis, a generic point can only be covered by another octant with that axis.
Consequently each octant extends along each of its axes into a union of octants
having the same axis. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace SquarePacking.HypercubePacking.Junction

abbrev Space := Euclidean 3
abbrev Frame := OrthonormalBasis (Fin 3) ℝ Space

def Parallel (u v : Space) : Prop := u = v ∨ u = -v

theorem Parallel.symm {u v : Space} (h : Parallel u v) : Parallel v u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

def axes (b : Frame) : Set Space := {v | ∃ i, Parallel v (b i)}

def openOctant (b : Frame) : Set Space := {x | ∀ i, 0 < ⟪b i, x⟫}
def closedOctant (b : Frame) : Set Space := {x | ∀ i, 0 ≤ ⟪b i, x⟫}
def cylinder (b : Frame) (i : Fin 3) : Set Space := {x | ∀ j, j ≠ i → 0 < ⟪b j, x⟫}

theorem axis_mem (b : Frame) (i : Fin 3) : b i ∈ axes b := ⟨i, Or.inl rfl⟩

theorem exists_openOctant (b : Frame) : (openOctant b).Nonempty := by
  refine ⟨b.repr.symm (WithLp.toLp 2 (fun _ => (1 : ℝ))), fun i => ?_⟩
  rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
  norm_num

theorem isOpen_openOctant (b : Frame) : IsOpen (openOctant b) := by
  simp only [openOctant, ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
    (continuous_const.inner continuous_id)

theorem isClosed_closedOctant (b : Frame) : IsClosed (closedOctant b) := by
  simp only [closedOctant, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_const.inner continuous_id)

theorem isOpen_cylinder (b : Frame) (i : Fin 3) : IsOpen (cylinder b i) := by
  simp only [cylinder, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun (_ : j ≠ i) =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)

/-- A full set of orthogonal octants through a point. Distinct signs on the
same cube give distinct octants when the point lies in a face or edge. -/
structure Tiling {ι : Type*} (B : ι → Frame) : Prop where
  covers : ∀ x : Space, ∃ a, x ∈ closedOctant (B a)
  disjoint : Pairwise fun a b => Disjoint (openOctant (B a)) (openOctant (B b))

theorem small_pos_step (x v : Space) {U : Set Space} (hU : U ∈ 𝓝 x) :
    ∃ t > (0 : ℝ), x + t • v ∈ U := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have hf : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by simpa using hc.tendsto 0
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hpos.and ((hf.mono_left nhdsWithin_le_nhds) hU)).exists

private theorem dense_inner_ne {v : Space} (hv : v ≠ 0) : Dense {x : Space | ⟪v, x⟫ ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  by_cases h : ⟪v, x⟫ = 0
  · obtain ⟨t, ht, hmem⟩ := small_pos_step x v
      (hU.mem_nhds hx)
    refine ⟨_, hmem, ?_⟩
    change ⟪v, x + t • v⟫ ≠ 0
    rw [inner_add_right, h, zero_add, real_inner_smul_right]
    exact mul_ne_zero ht.ne' (inner_self_ne_zero.mpr hv)
  · exact ⟨x, hx, h⟩

private def project (v x : Space) := x - ⟪v, x⟫ • v

private theorem inner_project (u v x : Space) : ⟪u, project v x⟫ = ⟪project v u, x⟫ := by
  simp only [project, inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm v u, mul_comm]

private theorem project_ne {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : ¬ Parallel u v) : project v u ≠ 0 := by
  intro he
  have h : u = ⟪v, u⟫ • v := sub_eq_zero.mp he
  have ha : |⟪v, u⟫| = 1 := by
    have hn := congrArg norm h
    simpa only [hu, norm_smul, Real.norm_eq_abs, hv, mul_one] using hn.symm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h1 | h1
  · exact hne (Or.inl (by simpa [h1] using h))
  · exact hne (Or.inr (by simpa [h1] using h))

private theorem dense_regular {ι : Type*} [Finite ι] (B : ι → Frame) :
    Dense {x : Space | ∀ a j, ⟪B a j, x⟫ ≠ 0} := by
  simp only [ofPred_forall]
  apply dense_iInter_of_isOpen
  · intro a
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_const.inner continuous_id)
      continuous_const
  · intro a
    apply dense_iInter_of_isOpen
    · exact fun _ => isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
    · exact fun j => dense_inner_ne ((B a).orthonormal.ne_zero j)

private theorem dense_regular_projection {ι : Type*} [Finite ι] (B : ι → Frame) {v : Space}
    (hv : ‖v‖ = 1) :
    Dense {x : Space | ∀ a j, ¬ Parallel (B a j) v → ⟪B a j, project v x⟫ ≠ 0} := by
  classical
  let I := {aj : ι × Fin 3 // ¬ Parallel (B aj.1 aj.2) v}
  let S (aj : I) := {x : Space | ⟪project v (B aj.val.1 aj.val.2), x⟫ ≠ 0}
  have hd : Dense (⋂ aj : I, S aj) := dense_iInter_of_isOpen
    (fun _ => isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const)
    (fun aj => dense_inner_ne (project_ne ((B _).norm_eq_one _) hv aj.property))
  apply hd.mono
  intro x hx a j h
  rw [inner_project]
  exact mem_iInter.mp hx ⟨(a, j), h⟩

/-- All octants that carry the given unoriented axis. -/
def axisRegion {ι : Type*} (B : ι → Frame) (v : Space) : Set Space :=
  ⋃ a : {a // v ∈ axes (B a)}, closedOctant (B a.val)

private theorem isClosed_axisRegion {ι : Type*} [Finite ι] (B : ι → Frame) (v : Space) :
    IsClosed (axisRegion B v) :=
  isClosed_iUnion_of_finite fun a => isClosed_closedOctant (B a.val)

private theorem disjoint_of_distinct {ι : Type*} {B : ι → Frame} (T : Tiling B)
    {a b : ι} (h : a ≠ b) {x : Space} (ha : x ∈ openOctant (B a))
    (hb : x ∈ openOctant (B b)) : False := disjoint_left.mp (T.disjoint h) ha hb

private theorem mem_axisRegion_of_regular {ι : Type*} [Finite ι] {B : ι → Frame}
    (T : Tiling B) (a : ι) (i : Fin 3) {x : Space} (hx : x ∈ cylinder (B a) i)
    (hr : ∀ b j, ¬ Parallel (B b j) (B a i) → ⟪B b j, project (B a i) x⟫ ≠ 0) :
    x ∈ axisRegion B (B a i) := by
  classical
  let v := B a i
  let z := project v x
  have hz : ⟪v, z⟫ = 0 := by
    simp [z, project, v, inner_sub_right, real_inner_smul_right]
  have hz' (j) (hj : j ≠ i) : ⟪B a j, z⟫ = ⟪B a j, x⟫ := by
    simp [z, project, v, inner_sub_right, real_inner_smul_right, (B a).inner_eq_zero hj]
  have approach (t : ℝ) (ht : 0 < t) : z + t • v ∈ openOctant (B a) := by
    intro j
    rw [inner_add_right, real_inner_smul_right]
    by_cases he : j = i
    · subst j
      change 0 < ⟪v, z⟫ + t * ⟪v, v⟫
      simpa [hz, v] using ht
    · simpa [hz' j he, v, (B a).inner_eq_zero he] using hx j he
  let O := ⋂ b : {b // v ∉ axes (B b)}, (closedOctant (B b.val))ᶜ
  have hO : IsOpen O := isOpen_iInter_of_finite fun b =>
    (isClosed_closedOctant (B b.val)).isOpen_compl
  have hzO : z ∈ O := by
    apply mem_iInter.mpr
    rintro ⟨b, hb⟩ hclosed
    have hopen : z ∈ openOctant (B b) := by
      intro j
      apply lt_of_le_of_ne (hclosed j)
      exact Ne.symm (hr b j (fun he => hb ⟨j, he.symm⟩))
    obtain ⟨t, ht, ht'⟩ := small_pos_step z v
      ((isOpen_openOctant _).mem_nhds hopen)
    exact disjoint_of_distinct T (a := a) (b := b)
      (fun e => hb (e ▸ axis_mem (B a) i)) (approach t ht) ht'
  obtain ⟨t, ht, htO⟩ := small_pos_step z (x - z)
    (hO.mem_nhds hzO)
  obtain ⟨b, hbt⟩ := T.covers (z + t • (x - z))
  have hb : v ∈ axes (B b) := by
    by_contra h
    exact (mem_iInter.mp htO ⟨b, h⟩) hbt
  refine mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
  obtain ⟨l, hl⟩ := hb
  intro j
  have hj := hbt j
  rw [inner_add_right, real_inner_smul_right, inner_sub_right] at hj
  by_cases e : j = l
  · subst j
    have hzl : ⟪B b l, z⟫ = 0 := by
      rcases hl with h | h
      · simpa only [h] using hz
      · simpa only [h, inner_neg_left, neg_eq_zero] using hz
    rw [hzl, zero_add, sub_zero] at hj
    exact nonneg_of_mul_nonneg_right hj ht
  · have hvj : ⟪B b j, v⟫ = 0 := by
      rcases hl with h | h <;> simp [h, (B b).inner_eq_zero e]
    have hzz : ⟪B b j, z⟫ = ⟪B b j, x⟫ := by
      simp [z, project, inner_sub_right, real_inner_smul_right, hvj]
    simpa only [hzz, sub_self, mul_zero, add_zero] using hj

/-- The union of the cones with a fixed axis contains each of their full
open cylinders, including points projecting to edges of the equatorial sectors. -/
theorem cylinder_subset_axisRegion {ι : Type*} [Finite ι] {B : ι → Frame}
    (T : Tiling B) (a : ι) (i : Fin 3) : cylinder (B a) i ⊆ axisRegion B (B a i) := by
  intro x hx
  by_contra h
  have hopen := (isOpen_cylinder (B a) i).inter (isClosed_axisRegion B (B a i)).isOpen_compl
  obtain ⟨y, hy, hreg⟩ := (dense_regular_projection B ((B a).norm_eq_one i)).inter_open_nonempty _
    hopen ⟨x, hx, h⟩
  exact hy.2 (mem_axisRegion_of_regular T a i hy.1 hreg)

/-- The same-axis tiles continue in both directions along the axis, including at
edges and vertices of the junction. -/
theorem line_mem_axisRegion {ι : Type*} [Finite ι] {B : ι → Frame}
    (T : Tiling B) (a : ι) (i : Fin 3) (r : ℝ) : r • B a i ∈ axisRegion B (B a i) := by
  by_contra h
  obtain ⟨w, hw⟩ := exists_openOctant (B a)
  obtain ⟨t, ht, hmiss⟩ := small_pos_step (r • B a i) w
    ((isClosed_axisRegion B _).isOpen_compl.mem_nhds h)
  apply hmiss
  apply cylinder_subset_axisRegion T a i
  intro j hj
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (B a).inner_eq_zero hj,
    mul_zero, zero_add]
  exact mul_pos ht (hw j)

theorem axes_relation {b : Frame} {u v : Space} (hu : u ∈ axes b) (hv : v ∈ axes b) :
    Parallel u v ∨ ⟪u, v⟫ = 0 := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> by_cases h : i = j
  all_goals first | (subst j; left; simp [Parallel]) | (right; simp [(b.inner_eq_zero h)])

/-- Two nonorthogonal and nonparallel axes cannot have overlapping open cylinders. -/
theorem disjoint_cylinders {ι : Type*} [Finite ι] {B : ι → Frame} (T : Tiling B)
    (a b : ι) (i j : Fin 3) (hn : ⟪B a i, B b j⟫ ≠ 0) (hp : ¬ Parallel (B a i) (B b j)) :
    Disjoint (cylinder (B a) i) (cylinder (B b) j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hmem, hreg⟩ := (dense_regular B).inter_open_nonempty _
    ((isOpen_cylinder _ _).inter (isOpen_cylinder _ _)) ⟨x, hx, hy⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp (cylinder_subset_axisRegion T a i hmem.1)
  obtain ⟨d, hd⟩ := mem_iUnion.mp (cylinder_subset_axisRegion T b j hmem.2)
  have hopen (e : ι) (h : y ∈ closedOctant (B e)) : y ∈ openOctant (B e) :=
    fun k => lt_of_le_of_ne (h k) (Ne.symm (hreg e k))
  have hcd : c.val = d.val := by
    by_contra h
    exact disjoint_of_distinct T h (hopen _ hc) (hopen _ hd)
  exact (axes_relation (b := B d.val) (hcd ▸ c.property) d.property).elim hp hn

end SquarePacking.HypercubePacking.Junction
