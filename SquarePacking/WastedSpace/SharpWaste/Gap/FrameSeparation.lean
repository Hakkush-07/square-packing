module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CleanFrame
public import SquarePacking.Geometry.OrientationStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Detecting two tile classes along a connected set -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι}

/-- On a connected set with little waste in every radius-ten disk,
one high point suffices to exclude every low point. -/
def OneClass (q : ι → UnitSquare) (H : Finset ι) (t : ℝ) :=
  ∀ S : Set Point, IsPreconnected S →
    (∀ z ∈ S, volume (frameHoles q (disk z 10)) ≤ ENNReal.ofReal t) →
    (∃ z ∈ S, ∃ i ∈ H, z ∈ (q i).openTile) →
    ∀ z ∈ S, ∀ i, z ∈ (q i).openTile → i ∈ H

private def beside (q : ι → UnitSquare) (P : ι → Prop) :=
  ⋃ i, ⋃ (_ : P i), ⋃ y ∈ (q i).openTile, disk y 1

private theorem near_iff {z : Point} {P : ι → Prop} :
    z ∈ beside q P ↔ ∃ i, P i ∧ (disk z 1 ∩ (q i).openTile).Nonempty := by
  simp only [beside,mem_iUnion,Set.Nonempty,mem_inter_iff]
  exact ⟨fun ⟨i,h,y,b,a⟩ => ⟨i,h,y,mem_disk_comm.mp a,b⟩,
    fun ⟨i,h,y,a,b⟩ => ⟨i,h,y,b,mem_disk_comm.mp a⟩⟩

private theorem near_self {z : Point} {i : ι} {P : ι → Prop}
    (hi : P i) (hz : z ∈ (q i).openTile) : z ∈ beside q P :=
  near_iff.mpr ⟨i,hi,z,Metric.mem_ball_self zero_lt_one,hz⟩

private theorem disk_hit (z : Point) {t : ℝ} (small : t ≤ 1)
    (cost : volume (frameHoles q (disk z 10)) ≤ ENNReal.ofReal t) :
    ∃ i, (disk z 1 ∩ (q i).openTile).Nonempty := by
  by_contra miss
  have sub : disk z 1 ⊆ frameHoles q (disk z 10) := by
    intro y hy
    refine ⟨disk_mono _ (by norm_num) hy,?_⟩
    exact fun h => let ⟨i,hi⟩ := mem_iUnion.mp h; miss ⟨i,y,hy,hi⟩
  have h := (measure_mono sub).trans (cost.trans (ENNReal.ofReal_le_ofReal small))
  rw [volume_disk,diskArea,ENNReal.ofReal_one,one_pow,one_mul] at h
  have le := ENNReal.toReal_mono ENNReal.one_ne_top h
  norm_num at le
  linarith [Real.pi_gt_three]

/-- The constant is uniform in the number of tiles and the length
of the set. A void big enough to break the chain pays for itself. -/
theorem one_class :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {s : ℝ},
      (Pairwise fun i j => Disjoint (q i).openTile (q j).openTile) →
      0 < s → s ≤ 1 →
      (∀ i ∈ H, ∀ j ∉ H, s ≤ orientationDist (q i).angle (q j).angle) →
      OneClass q H (c * s) := by
  obtain ⟨C,pc,rigid⟩ := exists_orientationDist_le_localWaste
  let c := 1 / (C + 1)
  have p : 0 < c := by unfold c; positivity
  have h : c ≤ 1 := (div_le_iff₀ (by positivity : 0 < C + 1)).mpr (by linarith)
  refine ⟨c,p,h,?_⟩
  intro ι q H s dis ps hs sep S conn cost hit z hz j hj
  by_contra low
  let U := beside q (· ∈ H)
  let V := beside q (· ∉ H)
  have op (P) : IsOpen (beside q P) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_disk ..
  have cover : S ⊆ U ∪ V := by
    intro w hw
    obtain ⟨i,hi⟩ := disk_hit w ((mul_le_of_le_one_right p.le hs).trans h) (cost w hw)
    by_cases b : i ∈ H
    · exact .inl (near_iff.mpr ⟨i,b,hi⟩)
    exact .inr (near_iff.mpr ⟨i,b,hi⟩)
  obtain ⟨y,hy,i,hi,yi⟩ := hit
  obtain ⟨w,hw,u,v⟩ := conn U V (op _) (op _) cover
    ⟨y,hy,near_self hi yi⟩ ⟨z,hz,near_self low hj⟩
  obtain ⟨a,ha,wa⟩ := near_iff.mp u
  obtain ⟨b,hb,wb⟩ := near_iff.mp v
  have close := rigid ι q dis w a b
    (wa.mono (inter_subset_inter (disk_mono _ (by norm_num)) (q a).openTile_subset_closedTile))
    (wb.mono (inter_subset_inter (disk_mono _ (by norm_num)) (q b).openTile_subset_closedTile))
  have sub : disk w 10 ∩ (⋃ i, (q i).closedTile)ᶜ ⊆ frameHoles q (disk w 10) :=
    fun _ hw' => ⟨hw'.1,fun g => hw'.2 (iUnion_mono (fun i => (q i).openTile_subset_closedTile) g)⟩
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans (cost w hw))
  rw [ENNReal.toReal_ofReal (by positivity)] at bound
  have lt : C * c < 1 := by
    rw [show C * c = C / (C + 1) by simp [c,div_eq_mul_inv],div_lt_iff₀ (by positivity)]
    linarith
  apply (mul_lt_of_lt_one_left ps lt).not_ge
  rw [mul_assoc]
  exact (sep a ha b hb).trans (close.trans (mul_le_mul_of_nonneg_left bound pc.le))

end SquarePacking.WastedSpace.SharpWaste.Gap
