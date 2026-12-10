module

public import SquarePacking.HypercubePacking.PackingLimits
public import SquarePacking.HypercubePacking.WallRigidity
import Mathlib.Topology.Baire.Lemmas

/-! # Rigidity above a covered patch of a wall -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace SquarePacking.HypercubePacking

variable {m : ℕ}

namespace UnitCube

/-- The height of the center of the bottom facet corresponding to axis `j`,
plus half its vertical width. It vanishes exactly at an aligned, seated facet. -/
def wallHeight {d : ℕ} (q : UnitCube d) (i j : Fin d) : ℝ :=
  q.center i + (∑ k, |q.heightRow i k|)/2 - |q.heightRow i j|

theorem tendsto_wallHeight {d : ℕ} {α : Type*} {l : Filter α} {q : α → UnitCube d}
    {Q : UnitCube d} (hq : Tendsto (fun n => (q n).parameters) l (𝓝 Q.parameters)) (i j : Fin d) :
    Tendsto (fun n => (q n).wallHeight i j) l (𝓝 (Q.wallHeight i j)) := by
  let e : Point d := Pi.single i 1
  have hframe : Tendsto (fun n => (q n).heightRow i) l (𝓝 (Q.heightRow i)) :=
    tendsto_frame hq (show Tendsto (fun _ : α => e) l (𝓝 e) from tendsto_const_nhds)
  have h (k : Fin d) : Tendsto (fun n => |(q n).heightRow i k|) l (𝓝 |Q.heightRow i k|) :=
    (tendsto_pi_nhds.mp hframe k).abs
  have hcent : Tendsto (fun n => (q n).center) l (𝓝 Q.center) := hq.fst_nhds
  have hc := tendsto_pi_nhds.mp hcent i
  exact (hc.add ((tendsto_finsetSum _ fun k _ => h k).div_const 2)).sub (h j)

end UnitCube

/-- If a finite packing covers an open wall patch, every tile that contains
an interior point directly above that patch at height in `[0,1]` is seated on
the wall with an intrinsic axis perpendicular to it. -/
theorem wallHeight_eq_zero_of_cover {ι : Type*} [Finite ι] (Q : ι → UnitCube (m + 1))
    (hd : Pairwise fun i j => Disjoint (Q i).openTile (Q j).openTile)
    (hf : ∀ i p, p ∈ (Q i).closedTile → 0 ≤ p 0)
    {U : Set (Point m)} (hU : IsOpen U)
    (cover : U ⊆ ⋃ i, (Q i).sectionAt 0) (i : ι) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hi : ∃ w ∈ U, Fin.cons z w ∈ (Q i).openTile) : ∃ j, (Q i).wallHeight 0 j = 0 := by
  let S := fun k => (Q k).sectionAt 0
  have hclosed (k : ι) : IsClosed (S k) :=
    (Q k).isClosed_closedTile.preimage (continuous_const.finCons continuous_id)
  have hden : Dense (⋂ k, (frontier (S k))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro k x; rw [closure_compl, interior_frontier (hclosed k)]; exact id
  let V := U ∩ Fin.cons (α := fun _ : Fin (m + 1) => ℝ) z ⁻¹' (Q i).openTile
  have hV : IsOpen V := hU.inter ((Q i).isOpen_openTile.preimage
    (continuous_const.finCons continuous_id))
  obtain ⟨w,hw,hreg⟩ := hden.inter_open_nonempty _ hV
    (show V.Nonempty from ⟨hi.choose,hi.choose_spec⟩)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (cover hw.1)
  have hk' : w ∈ interior (S k) :=
    self_sdiff_frontier (S k) ▸ ⟨hk,mem_iInter.mp hreg k⟩
  let p := Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (0 : ℝ) w
  have hlift := UnitCube.segment_subset_of_wall_interior (hf k) ⟨w,hk'⟩
    (show p ∈ (Q k).closedTile from hk) (show p 0 = 0 from rfl) hz
  have eqp : p + z • Pi.single (0 : Fin (m + 1)) (1:ℝ) = Fin.cons z w := by
    funext n; refine Fin.cases (by simp [p]) (fun _ => by simp [p]) n
  rw [eqp] at hlift
  have eqk : i = k := by
    by_contra hne
    have hsub : (Q k).closedTile ⊆ ((Q i).openTile)ᶜ := by
      rw [← (Q k).closure_openTile]
      exact closure_minimal (hd hne).symm.subset_compl_right (Q i).isOpen_openTile.isClosed_compl
    exact hsub hlift hw.2
  subst k
  obtain ⟨j,hj,hrest⟩ := UnitCube.aligned_of_wall_interior (hf i) ⟨w,hk'⟩
  have hwidth : ∑ l, |(Q i).heightRow 0 l| = 1 := by
    rw [Finset.sum_eq_single j, hj]
    · exact fun l _ hl => by rw [hrest l hl,abs_zero]
    · simp
  obtain ⟨v,hv,he,hmin⟩ := (Q i).exists_lowest_vertex 0
  have lower := hf i v hv
  have upper := hmin p hk
  change v 0 ≤ 0 at upper
  refine ⟨j,?_⟩
  rw [UnitCube.wallHeight,hwidth,hj]
  rw [hwidth] at he
  linarith

end SquarePacking.HypercubePacking
