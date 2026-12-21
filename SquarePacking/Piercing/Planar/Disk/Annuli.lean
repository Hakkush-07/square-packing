module

public import SquarePacking.Piercing.Planar.Disk.Cells
public import SquarePacking.HypercubePacking.LocalWaste

/-! # Attainment of optimal piercing density in disks

Use an unshifted lattice at each scale. The extra width paid for the
fundamental cells is bounded independently of the annulus.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar.Disk

open HypercubePacking MeasureTheory Set Real Filter Topology
open scoped ENNReal

def scale (j : ℕ) := ((j : ℝ) + 1) / (j + 2 : ℝ)

theorem scale_lt (j : ℕ) : scale j < 1 := by
  unfold scale
  rw [div_lt_iff₀ (by positivity)]
  linarith

def union (s : ℕ → ℝ) : Set Plane := ⋃ j, shell (s j) j

def last (R : ℝ) := ⌊√(R + 1)⌋₊

private theorem bracket {r : ℝ} (hr : 0 ≤ r) :
    (⌊√r⌋₊ : ℝ) ^ 2 ≤ r ∧ r < ((⌊√r⌋₊ : ℝ) + 1) ^ 2 := by
  exact ⟨(pow_le_pow_left₀ (by positivity) (Nat.floor_le (sqrt_nonneg r)) 2).trans_eq
    (sq_sqrt hr), (sqrt_lt hr (by positivity)).mp (Nat.lt_floor_add_one _)⟩

variable {s : ℕ → ℝ}

private theorem partial_count (hs : ∀ j, scale j ≤ s j ∧ s j ≤ 1)
    (n : ℕ) (F : Finset Plane) (h : ∀ p ∈ F, ∃ j < n, p ∈ shell (s j) j) :
    (F.card : ℝ) ≤ budget n := by
  classical
  induction n generalizing F with
  | zero =>
    have e : F = ∅ := Finset.eq_empty_of_forall_notMem
      (fun p hp => by obtain ⟨_,h',_⟩ := h p hp; omega)
    simp [e,budget]
  | succ n ih =>
    let B := F.filter (· ∈ shell (s n) n)
    have hb := shell_bound (j := n) (by positivity) (hs n).1 (hs n).2 B
      (fun _ hp => (Finset.mem_filter.mp hp).2)
    have ha := ih (F \ B) (by
      intro p hp
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨j,hj,jp⟩ := h p a
      have ne : j ≠ n := by
        rintro rfl
        exact b (Finset.mem_filter.mpr ⟨a,jp⟩)
      exact ⟨j,by omega,jp⟩)
    have size : ((F \ B).card : ℝ) + B.card = F.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    push_cast
    linarith only [size,ha,hb]

private theorem disk_count (hs : ∀ j, scale j ≤ s j ∧ s j ≤ 1) (R : ℝ)
    (F : Finset Plane) (h : (F : Set Plane) ⊆ union s ∩ ball R) :
    (F.card : ℝ) ≤ budget ((last R : ℝ) + 1) := by
  rw [← Nat.cast_succ]
  apply partial_count hs
  intro p hp
  obtain ⟨⟨j,hj⟩,hr⟩ := And.intro (mem_iUnion.mp (h hp).1) (h hp).2
  have le : (j : ℝ) ^ 2 ≤ R + 1 := by
    change radius p ≤ R at hr
    linarith [hj.2.1]
  have := Nat.le_floor ((le_sqrt_of_sq_le le) : (j : ℝ) ≤ √(R + 1))
  exact ⟨j,Nat.lt_succ_of_le this,hj⟩

theorem locallyFinite (hs : ∀ j, scale j ≤ s j ∧ s j ≤ 1) :
    LocallyFinite (union s) := by
  intro R
  by_contra inf
  obtain ⟨n,hn⟩ := exists_nat_gt (budget ((last R : ℝ) + 1))
  obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq inf n
  rw [← hcard] at hn
  exact hn.not_ge (disk_count hs R F hF)

private theorem error {x R : ℝ} (hx : 2 ≤ x) (hR : x ^ 2 ≤ R + 1) :
    budget (x + 1) ≤ 2 / √3 * (1 + 1000 / x) * (π * R ^ 2) := by
  have xp : 0 < x := by linarith
  have hp : 0 ≤ x ^ 2 - 1 := by nlinarith
  have h : (x + 1) ^ 4 + 64 * (x + 1) ^ 3 ≤ (1 + 1000 / x) * (x ^ 2 - 1) ^ 2 := by
    field_simp
    rw [← sub_nonneg]
    generalize h : x - 2 = z
    have hz : 0 ≤ z := by linarith
    rw [show x = z + 2 by linarith]
    ring_nf
    positivity
  unfold budget
  rw [show 2 / √3 * (1 + 1000 / x) * (π * R ^ 2) =
    2 / √3 * π * ((1 + 1000 / x) * R ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (by linarith) 2) (by positivity))) (by positivity)

theorem convergence (hs : ∀ j, scale j ≤ s j ∧ s j ≤ 1) (hit : Pierces (union s)) :
    Tendsto (ratio (union s)) atTop (𝓝 (2 / √3)) := by
  have loc := locallyFinite hs
  refine tendsto_order.mpr ⟨fun _ h => eventually_lower loc hit h,?_⟩
  intro c hc
  have div : Tendsto (fun R => (last R : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)))
  have lim : Tendsto (fun R => 2 / √3 * (1 + 1000 / (last R : ℝ))) atTop (𝓝 (2 / √3)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (div.const_div_atTop 1000)).const_mul (2 / √3)
  filter_upwards [lim.eventually (gt_mem_nhds hc),div.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with R h htwo hr
  refine lt_of_le_of_lt ?_ h
  rw [ratio, div_le_iff₀ (by positivity),Set.ncard_eq_toFinset_card _ (loc R)]
  exact (disk_count hs R _ (loc R).coe_toFinset.subset).trans
    (error htwo (bracket (r := R + 1) (by positivity)).1)

theorem closed_lattice : LocallyFinite (lattice 1) ∧ Pierces (lattice 1) ∧
    Tendsto (ratio (lattice 1)) atTop (𝓝 (2 / √3)) := by
  have hit : Pierces (lattice 1) := by
    intro q
    obtain ⟨i,j,h⟩ := triangular_hit q
    exact ⟨_,⟨i,j,(one_smul _ _).symm⟩,h⟩
  have eq : lattice 1 = union (fun _ => 1) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,b⟩ := bracket (show 0 ≤ radius p from norm_nonneg _)
      exact mem_iUnion.mpr ⟨⌊√(radius p)⌋₊,hp,by linarith,by linarith⟩
    · intro hp
      obtain ⟨_,h⟩ := mem_iUnion.mp hp
      exact h.1
  rw [eq] at hit ⊢
  have hs (j) : scale j ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨(scale_lt j).le,le_rfl⟩
  exact ⟨locallyFinite hs,hit,convergence hs hit⟩

theorem interior_annuli : LocallyFinite (union scale) ∧
    (∀ q : UnitCube 2, ∃ x ∈ union scale, x ∈ q.openTile) ∧
    Tendsto (ratio (union scale)) atTop (𝓝 (2 / √3)) := by
  have hs (j) : scale j ≤ scale j ∧ scale j ≤ 1 := ⟨le_rfl,(scale_lt j).le⟩
  have cover (q : UnitCube 2) : ∃ x ∈ union scale, x ∈ q.openTile := by
    let j := ⌊√(radius q.center)⌋₊
    obtain ⟨lo,hi⟩ := bracket (show 0 ≤ radius q.center from norm_nonneg _)
    have large : 1 < (scale j)⁻¹ :=
      (one_lt_inv₀ (show 0 < scale j by unfold scale; positivity)).mpr (scale_lt j)
    obtain ⟨m,n,h⟩ := triangular_hit (q.scaleCenter (scale j)⁻¹)
    let p := scale j • triangularPoint m n
    have mem : p ∈ q.openTile := by simpa only [inv_inv] using q.pull_scaleCenter large h
    have d : radius (p - q.center) ≤ 1 := by
      apply (UnitCube.norm_sub_center_le (q.openTile_subset_closedTile mem)).trans
      norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨p,mem_iUnion.mpr ⟨j,⟨m,n,rfl⟩,?_,?_⟩,mem⟩
    · unfold j; linarith [reverse p q.center]
    · unfold j; linarith [triangle p q.center]
  refine ⟨locallyFinite hs,cover,convergence hs ?_⟩
  intro q
  obtain ⟨x,hx,h⟩ := cover q
  exact ⟨x,hx,q.openTile_subset_closedTile h⟩

end SquarePacking.Piercing.Planar.Disk
