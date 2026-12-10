module

public import SquarePacking.HypercubePacking.Height
public import SquarePacking.HypercubePacking.Strip

/-! # A full facet on a wall forces an aligned intrinsic axis -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SquarePacking.HypercubePacking.UnitCube

variable {m : ℕ} {q : UnitCube (m + 1)}

/-- Each nonhorizontal intrinsic coordinate is fixed on the exposed bottom face. -/
private theorem floor_coord (hf : ∀ p ∈ q.closedTile, 0 ≤ p 0) {p : Point (m + 1)}
    (hp : p ∈ q.closedTile) (hz : p 0 = 0) (j : Fin (m + 1)) :
    q.heightRow 0 j * q.coord p j = -(|q.heightRow 0 j|/2) := by
  obtain ⟨v,hv,he,hmin⟩ := q.exists_lowest_vertex 0
  have h₀ := hf v hv
  have h₁ := hmin p hp
  have hh := q.height_displacement 0 (q.coord p)
  rw [coord,q.frame.symm_apply_apply] at hh
  change p 0 - q.center 0 = ∑ i, q.heightRow 0 i * q.coord p i at hh
  have nonneg (i : Fin (m + 1)) : 0 ≤ q.heightRow 0 i * q.coord p i + |q.heightRow 0 i|/2 := by
    have h := mul_le_mul_of_nonneg_left (mem_closedTile.mp hp i) (abs_nonneg (q.heightRow 0 i))
    have h' := neg_abs_le (q.heightRow 0 i*q.coord p i)
    rw [abs_mul] at h'
    linarith
  have hsum : (∑ i, (q.heightRow 0 i * q.coord p i + |q.heightRow 0 i|/2)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]; linarith
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nonneg i).mp hsum j (Finset.mem_univ _)
  linarith

private theorem frame_add (q : UnitCube (m + 1)) (p v : Point (m + 1)) (t : ℝ) :
    q.coord (p + t • v) = q.coord p + t • q.frame v := by
  simp only [coord,show p + t • v - q.center = (p - q.center) + t • v by abel,map_add,map_smul]

/-- A wall patch with relative interior belongs to a full facet. The normal is
an intrinsic unit axis, including its sign, in every dimension. -/
theorem aligned_of_wall_interior (hf : ∀ p ∈ q.closedTile, 0 ≤ p 0)
    (hwall : (interior (q.sectionAt 0)).Nonempty) :
    ∃ j : Fin (m + 1), |q.heightRow 0 j| = 1 ∧ ∀ k, k ≠ j → q.heightRow 0 k = 0 := by
  obtain ⟨y,hy⟩ := hwall
  let p : Point (m + 1) := Fin.cons 0 y
  have hp : p ∈ q.closedTile := (show y ∈ q.sectionAt 0 from interior_subset hy)
  have hz : p 0 = 0 := rfl
  obtain ⟨j,hj⟩ : ∃ j, q.heightRow 0 j ≠ 0 := by
    by_contra! hh
    simpa [hh] using q.sum_sq_heightRow 0
  have kill (v : Point (m + 1)) (hv : v 0 = 0) : q.frame v j = 0 := by
    let g (t : ℝ) := y + t • Fin.tail v
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ q.sectionAt 0 := by
      have h : Tendsto g (𝓝 0) (𝓝 y) := by simpa [g] using (hg.continuousAt (x := 0)).tendsto
      exact h (mem_interior_iff_mem_nhds.mp hy)
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ q.sectionAt 0 := ht.filter_mono nhdsWithin_le_nhds
    obtain ⟨t,htile,htpos⟩ := (hevent.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have heq : Fin.cons (α := fun _ : Fin (m+1) => ℝ) 0 (g t) = p + t • v := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [p,hv]
      · rfl
    change Fin.cons (α := fun _ : Fin (m+1) => ℝ) 0 (g t) ∈ q.closedTile at htile
    rw [heq] at htile
    have h := floor_coord hf htile (by simp [hz,hv]) j
    rw [frame_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    have h₀ := floor_coord hf hp hz j
    have he : q.heightRow 0 j * (t * q.frame v j) = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hj)).resolve_left (ne_of_gt htpos)
  have eqaxis (k : Fin (m + 1)) : (Pi.single k 1 : Point (m + 1)) j -
      q.heightRow 0 k * q.heightRow 0 j = 0 := by
    let v := q.frame.symm (Pi.single k 1) - q.heightRow 0 k • Pi.single 0 1
    have hv : v 0 = 0 := by
      simp [v,q.height_displacement,Pi.single_apply,mul_ite]
    have h := kill v hv
    simpa [v,map_sub,map_smul,heightRow] using h
  have hsq := eqaxis j
  simp only [Pi.single_eq_same] at hsq
  refine ⟨j,?_,?_⟩
  · apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]; nlinarith
  · intro k hk
    have hh := eqaxis k
    rw [Pi.single_eq_of_ne hk.symm,zero_sub,neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right hj

/-- A tile with a full facet on the floor extends a whole unit inward over
each point of that facet. -/
theorem segment_subset_of_wall_interior (hf : ∀ p ∈ q.closedTile, 0 ≤ p 0)
    (hwall : (interior (q.sectionAt 0)).Nonempty) {p : Point (m + 1)}
    (hp : p ∈ q.closedTile) (hz : p 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p + t • Pi.single 0 1 ∈ q.closedTile := by
  obtain ⟨j,hj,hrest⟩ := aligned_of_wall_interior hf hwall
  apply mem_closedTile.mpr
  intro k
  rw [frame_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change |q.coord p k + t*q.heightRow 0 k| ≤ _
  by_cases he : k = j
  · subst k
    have hc := floor_coord hf hp hz j
    rw [hj] at hc
    rcases abs_cases (q.heightRow 0 j) with ⟨h,_⟩ | ⟨h,_⟩
    · have hv : q.heightRow 0 j = 1 := h.symm.trans hj
      rw [hv] at hc ⊢
      rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
    · have hv : q.heightRow 0 j = -1 := by linarith
      rw [hv] at hc ⊢
      rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  · simpa [hrest k he] using mem_closedTile.mp hp k

end SquarePacking.HypercubePacking.UnitCube
