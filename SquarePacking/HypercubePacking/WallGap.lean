module

public import SquarePacking.HypercubePacking.WallCover
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform gaps near a covered wall -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

variable {m : ℕ}

/-- The layer of height one over an open patch of the floor. -/
def wallCylinder (U : Set (Point m)) : Set (Point (m + 1)) :=
  {p | p 0 ∈ Ioo (0:ℝ) 1 ∧ Fin.tail p ∈ U}

private theorem isOpen_wallCylinder {U : Set (Point m)} (hU : IsOpen U) :
    IsOpen (wallCylinder U) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (hU.preimage (continuous_pi fun i => continuous_apply i.succ))

private theorem floor_cover_of_cylinder {ι : Type*} [Finite ι] {Q : ι → UnitCube (m + 1)}
    {U : Set (Point m)} (h : wallCylinder U ⊆ ⋃ i, (Q i).closedTile) :
    U ⊆ ⋃ i, (Q i).sectionAt 0 := by
  intro w hw
  let c := fun z : ℝ => Fin.cons (α := fun _ : Fin (m + 1) => ℝ) z w
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c,Fin.cons_zero]; fun_prop
    · simp only [c,Fin.cons_succ]; fun_prop
  have hinc : Ioo (0:ℝ) 1 ⊆ c ⁻¹' ⋃ i, (Q i).closedTile := by
    intro z hz
    apply h
    exact ⟨by simpa [c] using hz, by simpa [c] using hw⟩
  have hh := closure_minimal hinc ((isClosed_iUnion_of_finite fun i =>
    (Q i).isClosed_closedTile).preimage hc)
  rw [closure_Ioo zero_ne_one] at hh
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hh (show (0:ℝ) ∈ Icc 0 1 by simp))
  exact mem_iUnion.mpr ⟨i,hi⟩

/-- A bounded finite local configuration containing a marked tile strictly
over an open floor patch leaves uniformly positive volume unused if every
one of the marked tile's facets stays away from exact alignment and contact. -/
theorem uniform_wall_gap (n : ℕ) (U : Set (Point m)) (hU : IsOpen U) (h₀ : (0 : Point m) ∈ U)
    (R : ℝ) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ η > (0 : ℝ), ∀ (Q : Fin (n+1) → UnitCube (m + 1)) (z : ℝ), z ∈ Icc (0:ℝ) 1 →
      (∀ i, (Q i).center ∈ Metric.closedBall 0 R) →
      (∀ i p, p ∈ (Q i).closedTile → 0 ≤ p 0) →
      (Pairwise fun i j => Disjoint (Q i).openTile (Q j).openTile) →
      (∀ j, |(Q 0).coord (Fin.cons z (0 : Point m)) j| ≤ 1/2-μ) →
      (∀ j, ε ≤ (Q 0).wallHeight 0 j) →
      ENNReal.ofReal η ≤ volume (wallCylinder U \ ⋃ i, (Q i).closedTile) := by
  classical
  by_contra! hc
  let t := fun l : ℕ => (1 : ℝ)/((l : ℝ)+1)
  have ht (l : ℕ) : 0 < t l := by dsimp [t]; positivity
  choose Q z hz hb hf hd hm hbad hvol using fun l => hc (t l) (ht l)
  obtain ⟨z₀,hz₀,ψ,hψ,hzlim⟩ := isCompact_Icc.tendsto_subseq hz
  obtain ⟨L,φ,hφ,hlim⟩ := exists_subseq_cube_parameters (fun l => Q (ψ l)) R (fun l => hb (ψ l))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := (hψ.comp hφ).tendsto_atTop
  have hL (i) : Tendsto (fun l => (Q (θ l) i).parameters) atTop (𝓝 (L i).parameters) := hlim i
  have hzL : Tendsto (fun l => z (θ l)) atTop (𝓝 z₀) := hzlim.comp hφ.tendsto_atTop
  have hfloor (i) : (L i).closedTile ⊆ {p | 0 ≤ p 0} := by
    rw [← (L i).closure_openTile]
    apply closure_minimal _ (isClosed_le continuous_const (continuous_apply 0))
    intro p hp
    obtain ⟨l,hl⟩ := (UnitCube.eventually_inside_openTile (hL i) hp).exists
    exact hf (θ l) i p ((Q (θ l) i).openTile_subset_closedTile hl)
  have hdis := disjoint_openTile_of_tendsto hL fun l => hd (θ l)
  have hpoint : Fin.cons z₀ (0 : Point m) ∈ (L 0).openTile := by
    apply UnitCube.mem_openTile.mpr
    have hp : Tendsto (fun l => Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (z (θ l)) (0 : Point m))
        atTop (𝓝 (Fin.cons z₀ (0 : Point m))) := by
      apply tendsto_pi_nhds.mpr
      intro i; refine Fin.cases (by simpa using hzL)
        (fun _ => by simp) i
    intro j
    have hcoord := (tendsto_pi_nhds.mp (UnitCube.tendsto_coord (hL 0) hp) j).abs
    exact (le_of_tendsto hcoord (Eventually.of_forall fun l => hm (θ l) j)).trans_lt (by linarith)
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have wlim : Tendsto (fun l => volume (wallCylinder U \ ⋃ i, (Q (θ l) i).closedTile))
      atTop (𝓝 0) := by
    have he := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht0.comp hθ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using he)
      (fun _ => zero_le) (fun l => (hvol (θ l)).le)
  have cover := covered_of_tendsto_waste_zero (isOpen_wallCylinder hU) hL wlim
  obtain ⟨j,hj⟩ := wallHeight_eq_zero_of_cover L hdis hfloor hU
    (floor_cover_of_cylinder cover) 0 hz₀ ⟨0,h₀,hpoint⟩
  have h := ge_of_tendsto (UnitCube.tendsto_wallHeight (hL 0) 0 j)
    (Eventually.of_forall fun l => hbad (θ l) j)
  linarith

end SquarePacking.HypercubePacking
