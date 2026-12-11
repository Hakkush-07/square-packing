module

public import SquarePacking.CubePacking.Asymptotics.FaceConservation
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Normed.Module.Connected

/-! # Positive-area contacts across a separating plane

The transverse frames at a two-frame junction give two partitions of the
plane into four quadrants. Their open sectors cover the punctured plane, so
their bipartite positive-area overlap graph is connected. Assigning the same
cube to several quadrants preserves the resulting propagation estimate. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace SquarePacking.HypercubePacking.Junction.SeparatingPlane

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Basis := OrthonormalBasis (Fin 2) ℝ Plane
abbrev Signs := Fin 2 → Bool
abbrev Sector := Signs ⊕ Signs

def quadrant (A : Basis) (s : Signs) : Set Plane :=
  {x | ∀ i, if s i then 0 < ⟪A i, x⟫ else ⟪A i, x⟫ < 0}

def sector (A B : Basis) : Sector → Set Plane := Sum.elim (quadrant A) (quadrant B)

private theorem isOpen_quadrant (A : Basis) (s : Signs) : IsOpen (quadrant A s) := by
  simp only [quadrant, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  cases s i
  · simp only [Bool.false_eq_true, ite_false]
    exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
  · simp only [ite_true]
    exact isOpen_lt continuous_const (continuous_const.inner continuous_id)

private theorem quadrant_nonempty (A : Basis) (s : Signs) : (quadrant A s).Nonempty := by
  let v (i : Fin 2) : ℝ := if s i then 1 else -1
  refine ⟨A.repr.symm (WithLp.toLp 2 v), fun i => ?_⟩
  rw [← A.repr_apply_apply, A.repr.apply_symm_apply]
  change if s i then 0 < v i else v i < 0
  cases h : s i <;> simp [v, h]

private theorem zero_notMem_quadrant (A : Basis) (s : Signs) : (0 : Plane) ∉ quadrant A s := by
  intro h
  have h₀ := h 0
  cases he : s 0 <;> simp [he] at h₀

private theorem sign_unique {A : Basis} {s t : Signs} {x : Plane}
    (hx : x ∈ quadrant A s) (hy : x ∈ quadrant A t) : s = t := by
  funext i
  have h := hx i
  have k := hy i
  cases hs : s i <;> cases ht : t i <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_eq_false] <;> linarith

/-- A transverse vector on one coordinate line is a multiple of the other basis vector. -/
private theorem along_other_axis (A : Basis) (x : Plane) (i : Fin 2) (hi : ⟪A i, x⟫ = 0) :
    ∃ j, x = ⟪A j, x⟫ • A j := by
  have he := A.sum_repr' x
  rw [Fin.sum_univ_two] at he
  fin_cases i
  · change ⟪A 0, x⟫ = 0 at hi
    exact ⟨1, by simpa [hi] using he.symm⟩
  · change ⟪A 1, x⟫ = 0 at hi
    exact ⟨0, by simpa [hi] using he.symm⟩

/-- The two transverse bases have no unoriented axis in common. -/
def Distinct (A B : Basis) : Prop := ∀ i j, A i ≠ B j ∧ A i ≠ -B j

private theorem oblique {A B : Basis} (h : Distinct A B) (i j : Fin 2) : ⟪A i, B j⟫ ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := along_other_axis A (B j) i hz
  have hn := congrArg norm hk
  simp only [A.orthonormal.norm_eq_one, B.orthonormal.norm_eq_one, norm_smul, Real.norm_eq_abs,
    mul_one] at hn
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn.symm with hp | hm
  · exact (h k j).1 (by simpa [hp] using hk.symm)
  · exact (h k j).2 (by rw [hk, hm]; simp)

private theorem exists_quadrant (A : Basis) {x : Plane} (hx : ∀ i, ⟪A i, x⟫ ≠ 0) :
    ∃ s : Signs, x ∈ quadrant A s := by
  refine ⟨fun i => decide (0 < ⟪A i, x⟫), fun i => ?_⟩
  by_cases h : 0 < ⟪A i, x⟫
  · simp [h]
  · simpa [h] using lt_of_le_of_ne (le_of_not_gt h) (hx i)

private theorem cover {A B : Basis} (h : Distinct A B) {x : Plane} (hx : x ≠ 0) :
    ∃ i, x ∈ sector A B i := by
  by_cases ha : ∀ i, ⟪A i, x⟫ ≠ 0
  · obtain ⟨s, hs⟩ := exists_quadrant A ha
    exact ⟨Sum.inl s, hs⟩
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    obtain ⟨k, hk⟩ := along_other_axis A x i hi
    have hn : ⟪A k, x⟫ ≠ 0 := fun hz => hx (by simpa [hz] using hk)
    obtain ⟨s, hs⟩ := exists_quadrant B (fun j => by
      calc
        ⟪B j, x⟫ = ⟪B j, ⟪A k, x⟫ • A k⟫ := congrArg (fun y => ⟪B j, y⟫) hk
        _ = ⟪A k, x⟫ * ⟪A k, B j⟫ := by rw [real_inner_smul_right, real_inner_comm (B j)]
        _ ≠ 0 := mul_ne_zero hn (oblique h k j))
    exact ⟨Sum.inr s, hs⟩

private theorem isOpen_sector (A B : Basis) (u : Sector) : IsOpen (sector A B u) := by
  cases u <;> exact isOpen_quadrant _ _

/-- An edge is a positive-area overlap across the separating plane. -/
def contactGraph (A B : Basis) : SimpleGraph Sector where
  Adj u v := u ≠ v ∧ 0 < volume (sector A B u ∩ sector A B v)
  symm := ⟨fun u v h => ⟨h.1.symm, inter_comm (sector A B u) (sector A B v) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem contact_across_sides {A B : Basis} {u v : Sector} (h : (contactGraph A B).Adj u v) :
    (u.isLeft = true ∧ v.isRight = true) ∨ (u.isRight = true ∧ v.isLeft = true) := by
  obtain ⟨x, hx, hy⟩ := ((isOpen_sector A B u).inter (isOpen_sector A B v)).measure_pos_iff
    volume |>.mp h.2
  cases u with
  | inl s =>
    cases v with
    | inl t => exact (h.1 (congrArg Sum.inl (sign_unique hx hy))).elim
    | inr t => exact Or.inl ⟨rfl, rfl⟩
  | inr s =>
    cases v with
    | inl t => exact Or.inr ⟨rfl, rfl⟩
    | inr t => exact (h.1 (congrArg Sum.inr (sign_unique hx hy))).elim

/-- The two sets of four sectors form a connected positive-area contact graph.
Points on a quadrant boundary on one side are interior to a sector on the other. -/
theorem contactGraph_connected {A B : Basis} (h : Distinct A B) : (contactGraph A B).Connected := by
  classical
  let G := contactGraph A B
  have hc := (isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) (0 : Plane)).isPreconnected
  have inside (i : Sector) : ∃ x, x ≠ 0 ∧ x ∈ sector A B i := by
    have H (E : Basis) (s : Signs) : ∃ x, x ≠ 0 ∧ x ∈ quadrant E s := by
      obtain ⟨x, hx⟩ := quadrant_nonempty E s
      exact ⟨x, fun he => zero_notMem_quadrant E s (he ▸ hx), hx⟩
    cases i <;> exact H _ _
  refine ⟨fun u v => ?_⟩
  by_contra hn
  let U := ⋃ i : {i // G.Reachable u i}, sector A B i.val
  let V := ⋃ i : {i // ¬G.Reachable u i}, sector A B i.val
  have hoU : IsOpen U := isOpen_iUnion fun _ => isOpen_sector _ _ _
  have hoV : IsOpen V := isOpen_iUnion fun _ => isOpen_sector _ _ _
  have cov : ({0}ᶜ : Set Plane) ⊆ U ∪ V := by
    intro x hx
    obtain ⟨i, hi⟩ := cover h hx
    by_cases r : G.Reachable u i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i, r⟩, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, r⟩, hi⟩)
  obtain ⟨x, hx, hxu⟩ := inside u
  obtain ⟨y, hy, hyv⟩ := inside v
  obtain ⟨z, _, hzU, hzV⟩ := hc U V hoU hoV cov
    ⟨x, hx, mem_iUnion.mpr ⟨⟨u, SimpleGraph.Reachable.rfl⟩, hxu⟩⟩
    ⟨y, hy, mem_iUnion.mpr ⟨⟨v, hn⟩, hyv⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
  obtain ⟨j, hj⟩ := mem_iUnion.mp hzV
  have edge : G.Adj i.val j.val := ⟨fun he => j.property (he ▸ i.property),
    ((isOpen_sector A B i).inter (isOpen_sector A B j)).measure_pos volume ⟨z, hi, hj⟩⟩
  exact j.property (i.property.trans edge.reachable)

/-- If the mismatch on each contact is at most `η`, the mismatch between any
two separating faces is at most `7η`. Labels may repeat for a cube occupying
several quadrants. This applies to both normal vectors and plane offsets. -/
theorem mismatch_le_seven {A B : Basis} (h : Distinct A B) {X : Type*} [PseudoMetricSpace X]
    (f : Sector → X) {η : ℝ} (hη : 0 ≤ η)
    (edge : ∀ u v, (contactGraph A B).Adj u v → dist (f u) (f v) ≤ η) (u v : Sector) :
    dist (f u) (f v) ≤ 7 * η := by
  let G := contactGraph A B
  have along {a b : Sector} (p : G.Walk a b) : dist (f a) (f b) ≤ (p.length : ℝ) * η := by
    induction p with
    | nil => simp
    | @cons a b c e p ih =>
      exact (dist_triangle (f a) (f b) (f c)).trans (by
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add_one]
        linarith only [edge a b e, ih])
  obtain ⟨p, hp, _⟩ := (contactGraph_connected h).exists_path_of_dist u v
  have hlen := hp.length_lt
  have hcard : Fintype.card Sector = 8 := by decide
  have hp' : p.length ≤ 7 := by omega
  exact (along p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp') hη)

/-- For two transverse sector partitions realized by regular contacts in a
packing, every separating normal agrees to first order in the waste of the
same surrounding ball. Each sector overlap may be witnessed at a different
point. Cubes spanning several sectors may receive repeated labels. -/
theorem separating_normals_at_contacts {ι : Type*} [Finite ι] {q : ℕ → ι → UnitCube 3}
    {Q : ι → UnitCube 3} (ht : ∀ i,
      Tendsto (fun n => (q n i).parameters) atTop (𝓝 (Q i).parameters))
    (hd : ∀ n, Pairwise fun i j => Disjoint (q n i).openTile (q n j).openTile)
    {A B : Basis} (h : Distinct A B) (label : Sector → ι) (axis : Sector → SignedAxis)
    (p : Point 3) (R : ℝ)
    (height : ∀ s, 0 < (axis (.inl s)).normal (Q (label (.inl s))) 0)
    (contacts : ∀ s t, (contactGraph A B).Adj (.inl s) (.inr t) →
      label (.inl s) ≠ label (.inr t) ∧ ∃ y ∈ Metric.ball p R,
        y ∈ (axis (.inl s)).relativeFace (Q (label (.inl s))) (1 / 2) ∧
        y ∈ (axis (.inr t)).relativeFace (Q (label (.inr t))) (-(1 / 2))) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : Sector,
      ‖(axis u).normal (q n (label u)) - (axis v).normal (q n (label v))‖ ≤
        C * volume.real (Metric.ball p R \ ⋃ i, (q n i).closedTile) := by
  classical
  let G := contactGraph A B
  let N (n : ℕ) (u : Sector) := (axis u).normal (q n (label u))
  let w (n : ℕ) := volume.real (Metric.ball p R \ ⋃ i, (q n i).closedTile)
  have onPair (a : Signs × Signs) : ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      G.Adj (.inl a.1) (.inr a.2) → dist (N n (.inl a.1)) (N n (.inr a.2)) ≤ c * w n := by
    by_cases he : G.Adj (.inl a.1) (.inr a.2)
    · obtain ⟨hne, y, hy, hl, hu⟩ := contacts _ _ he
      have hc := FaceContact.of_relative_interiors (disjoint_openTile_of_tendsto ht hd) hne hl hu
        (height a.1)
      obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hy)
      obtain ⟨r, hr, H⟩ := face_matching_at_contact ht hd hc hρ
      have hpos : 0 < 2 * r ^ 3 := by positivity
      refine ⟨1 / (2 * r ^ 3), by positivity, ?_⟩
      filter_upwards [H] with n hn
      intro _
      have hfin : volume (Metric.ball p R \ ⋃ i, (q n i).closedTile) ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall p R).measure_ne_top
          (measure_mono (sdiff_subset.trans Metric.ball_subset_closedBall))
      have hm := measureReal_mono (μ := volume)
        (sdiff_subset_sdiff_left (t := ⋃ i, (q n i).closedTile) hsub) hfin
      have bound : 2 * r ^ 3 * dist (N n (.inl a.1)) (N n (.inr a.2)) ≤ w n := by
        dsimp only [N, w]
        rw [dist_eq_norm]
        linarith only [hn.2.2, hm]
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hpos).mpr (by linarith only [bound])
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ hh => (he hh).elim⟩
  choose c hc H using onPair
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  refine ⟨7 * c m, mul_pos (by norm_num) (hc m), ?_⟩
  filter_upwards [eventually_all.mpr H] with n hn
  have across (s t : Signs) (he : G.Adj (.inl s) (.inr t)) :
      dist (N n (.inl s)) (N n (.inr t)) ≤ c m * w n :=
    (hn (s, t) he).trans (mul_le_mul_of_nonneg_right (hm _ (Finset.mem_univ _)) measureReal_nonneg)
  have edge (u v : Sector) (he : G.Adj u v) : dist (N n u) (N n v) ≤ c m * w n := by
    have Hs := contact_across_sides he
    cases u with
    | inl s =>
      cases v with
      | inl t => simp at Hs
      | inr t => exact across s t he
    | inr t =>
      cases v with
      | inl s => simpa only [dist_comm] using across s t he.symm
      | inr s => simp at Hs
  intro u v
  have Huv := mismatch_le_seven h (N n) (mul_nonneg (hc m).le measureReal_nonneg) edge u v
  simpa only [dist_eq_norm, mul_assoc, N, w] using Huv

end SquarePacking.HypercubePacking.Junction.SeparatingPlane
