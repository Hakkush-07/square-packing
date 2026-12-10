module

public import SquarePacking.HypercubePacking.LocalWaste
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Limits of local packings of arbitrarily oriented hypercubes -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace SquarePacking.HypercubePacking

namespace UnitCube

variable {d : ℕ}

/-- The center and the inverse orthogonal frame, with the operator norm topology. -/
def parameters (q : UnitCube d) : Point d × (Euclidean d →L[ℝ] Euclidean d) :=
  (q.center, q.orientation.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem tendsto_frame {α : Type*} {l : Filter α} {q : α → UnitCube d} {Q : UnitCube d}
    {x : α → Point d} {p : Point d} (hq : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters))
    (hx : Tendsto x l (𝓝 p)) : Tendsto (fun n => (q n).frame (x n)) l (𝓝 (Q.frame p)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hc : Continuous (fun v : (Euclidean d →L[ℝ] Euclidean d) × Euclidean d => v.1 v.2) :=
    continuous_fst.clm_apply continuous_snd
  exact e.continuous.continuousAt.tendsto.comp
    (hc.continuousAt.tendsto.comp
      (hq.snd_nhds.prodMk_nhds (e.symm.continuous.continuousAt.tendsto.comp hx)))

theorem tendsto_coord {α : Type*} {l : Filter α} {q : α → UnitCube d} {Q : UnitCube d}
    {x : α → Point d} {p : Point d} (hq : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters))
    (hx : Tendsto x l (𝓝 p)) : Tendsto (fun n => (q n).coord (x n)) l (𝓝 (Q.coord p)) :=
  tendsto_frame hq (hx.sub hq.fst_nhds)

theorem eventually_outside_closedTile {α : Type*} {l : Filter α} {q : α → UnitCube d}
    {Q : UnitCube d} {x : α → Point d} {p : Point d}
    (hq : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters))
    (hx : Tendsto x l (𝓝 p)) (hp : p ∉ Q.closedTile) : ∀ᶠ n in l, x n ∉ (q n).closedTile :=
  (tendsto_coord hq hx).eventually (isClosed_Icc.isOpen_compl.mem_nhds (show Q.coord p ∈ _ from hp))

theorem eventually_inside_openTile {α : Type*} {l : Filter α} {q : α → UnitCube d} {Q : UnitCube d}
    {p : Point d} (hq : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters))
    (hp : p ∈ Q.openTile) : ∀ᶠ n in l, p ∈ (q n).openTile :=
  (tendsto_coord hq (tendsto_const_nhds (x := p))).eventually
    ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds (show Q.coord p ∈ _ from hp))

@[simp] theorem closure_openTile (q : UnitCube d) : closure q.openTile = q.closedTile := by
  let e := (Homeomorph.addRight (-q.center)).trans q.frame.toHomeomorph
  have he : q.coord = e := funext fun p => by simp [coord, e, sub_eq_add_neg]
  rw [openTile, closedTile, he, ← e.preimage_closure, ← pi_univ_Icc, closure_pi_set]
  simp only [closure_Ioo (by norm_num : -(1/2 : ℝ) ≠ 1/2)]

end UnitCube

variable {d : ℕ}

/-- A finite labelled family of cubes with bounded centers admits a common
subsequence converging to genuine unit cubes. -/
theorem exists_subseq_cube_parameters {ι : Type*} [Finite ι] (tile : ℕ → ι → UnitCube d)
    (R : ℝ) (hb : ∀ n i, (tile n i).center ∈ Metric.closedBall 0 R) :
    ∃ (Q : ι → UnitCube d) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (fun n => (tile (φ n) i).parameters) atTop (𝓝 (Q i).parameters) := by
  let K := Metric.closedBall (0 : Point d) R ×ˢ
    Metric.closedBall (0 : Euclidean d →L[ℝ] Euclidean d) 1
  have hK : IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  obtain ⟨L,_,φ,hφ,hL⟩ := (isCompact_pi_infinite (fun _ : ι => hK)).tendsto_subseq
    (x := fun n i => (tile n i).parameters) (fun n i => ⟨hb n i, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (tile n i).orientation.symm.toLinearIsometry.norm_toContinuousLinearMap_le⟩)
  have ht (i : ι) : Tendsto (fun n => (tile (φ n) i).parameters) atTop (𝓝 (L i)) :=
    tendsto_pi_nhds.mp hL i
  have hn (i : ι) (v : Euclidean d) : ‖(L i).2 v‖ = ‖v‖ := by
    have hc : Continuous (fun T : Euclidean d →L[ℝ] Euclidean d => T v) :=
      continuous_id.clm_apply continuous_const
    have hv := (hc.continuousAt.tendsto.comp (ht i).snd_nhds).norm
    change Tendsto (fun n => ‖(tile (φ n) i).orientation.symm v‖) atTop _ at hv
    simp only [LinearIsometryEquiv.norm_map] at hv
    exact tendsto_nhds_unique hv tendsto_const_nhds
  let E (i : ι) : Euclidean d →ₗᵢ[ℝ] Euclidean d := ⟨(L i).2.toLinearMap, hn i⟩
  refine ⟨fun i => ⟨(L i).1, ((E i).toLinearIsometryEquiv rfl).symm⟩,φ,hφ,fun i => ?_⟩
  exact ht i

/-- Disjoint interiors persist for the limiting cubes of a packing. -/
theorem disjoint_openTile_of_tendsto {ι α : Type*} {l : Filter α} [l.NeBot]
    {tile : α → ι → UnitCube d} {Q : ι → UnitCube d}
    (ht : ∀ i, Tendsto (fun n => (tile n i).parameters) l (𝓝 (Q i).parameters))
    (hd : ∀ n, Pairwise fun i j => Disjoint (tile n i).openTile (tile n j).openTile) :
    Pairwise fun i j => Disjoint (Q i).openTile (Q j).openTile := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨n,h₁,h₂⟩ := ((UnitCube.eventually_inside_openTile (ht i) hi).and
    (UnitCube.eventually_inside_openTile (ht j) hj)).exists
  exact Set.disjoint_left.mp (hd n hij) h₁ h₂

/-- A limit of local configurations with vanishing uncovered volume covers
the whole open domain. Finite labelled families suffice. -/
theorem covered_of_tendsto_waste_zero {ι α : Type*} [Finite ι] {l : Filter α} [l.NeBot]
    {tile : α → ι → UnitCube d} {Q : ι → UnitCube d} {D : Set (Point d)} (hD : IsOpen D)
    (ht : ∀ i, Tendsto (fun n => (tile n i).parameters) l (𝓝 (Q i).parameters))
    (hw : Tendsto (fun n => volume (D \ ⋃ i, (tile n i).closedTile)) l (𝓝 0)) :
    D ⊆ ⋃ i, (Q i).closedTile := by
  intro p hp
  by_contra hmiss
  have hs : ∀ᶠ z : α × Point d in l ×ˢ 𝓝 p, ∀ i, z.2 ∉ (tile z.1 i).closedTile := by
    apply eventually_all.mpr
    intro i
    exact UnitCube.eventually_outside_closedTile ((ht i).comp tendsto_fst) tendsto_snd
      (fun hi => hmiss (mem_iUnion.mpr ⟨i,hi⟩))
  obtain ⟨A,hA,V,hV,hsep⟩ := eventually_prod_iff.mp hs
  let B := D ∩ {x | V x}
  have hB : B ∈ 𝓝 p := inter_mem (hD.mem_nhds hp) hV
  have hle : ∀ᶠ n in l, volume B ≤ volume (D \ ⋃ i, (tile n i).closedTile) := by
    filter_upwards [hA] with n hn
    exact measure_mono fun x hx => ⟨hx.1,fun hy => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact hsep hn hx.2 i hi⟩
  exact (volume.measure_pos_of_mem_nhds hB).not_ge (ge_of_tendsto hw hle)

end SquarePacking.HypercubePacking
