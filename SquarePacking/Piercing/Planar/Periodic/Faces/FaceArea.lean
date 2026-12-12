module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Circle
public import SquarePacking.Piercing.Planar.Periodic.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Area of open triangular faces in a period cell

The open unit square splits along its diagonal into two equal triangles.
An affine map takes one of them to a face. Averaging translates over a
period cell counts its full area even if its vertices lie in different cells.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory Set
open scoped ENNReal

/-- Strict barycentric combinations of three sites. -/
def openFace (x y z : Point 2) : Set (Point 2) :=
  {p | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    a • x + b • y + c • z = p}

variable {x y z p : Point 2}

theorem openFace_cycle (x y z : Point 2) : openFace x y z = openFace y z x := by
  ext p
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    exact ⟨b, c, a, hb, hc, ha, by linarith, by ac_rfl⟩
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    exact ⟨c, a, b, hc, ha, hb, by linarith, by ac_rfl⟩

theorem openFace_add (v : Point 2) :
    p + v ∈ openFace (x + v) (y + v) (z + v) ↔ p ∈ openFace x y z := by
  have act (a b c : ℝ) (h : a + b + c = 1) :
      a • (x + v) + b • (y + v) + c • (z + v) = a • x + b • y + c • z + v := by
    simp only [smul_add]
    have hv : a • v + b • v + c • v = v := by rw [← add_smul, ← add_smul, h, one_smul]
    calc
      _ = a • x + b • y + c • z + (a • v + b • v + c • v) := by ac_rfl
      _ = _ := by rw [hv]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h, he⟩
    rw [act a b c h] at he
    exact ⟨a, b, c, ha, hb, hc, h, add_right_cancel he⟩
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    exact ⟨a, b, c, ha, hb, hc, h, act a b c h⟩

theorem turn_positive_of_mem_openFace (ht : 0 < turn x y z) (hp : p ∈ openFace x y z) :
    0 < turn x y p := by
  obtain ⟨a, b, c, _, _, hc, h, rfl⟩ := hp
  convert mul_pos hc ht using 1
  simp only [turn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (y 0 * x 1 - y 1 * x 0) * h

theorem turn_second_of_mem_openFace (ht : 0 < turn x y z) (hp : p ∈ openFace x y z) :
    0 < turn x p z := by
  rw [turn_cycle, turn_cycle p]
  rw [openFace_cycle, openFace_cycle y] at hp
  rw [turn_cycle, turn_cycle y] at ht
  exact turn_positive_of_mem_openFace ht hp

private def lowerTriangle : Set (Point 2) :=
  {p | 0 < p 1 ∧ p 1 < p 0 ∧ p 0 < 1}

private theorem lower_open : IsOpen lowerTriangle :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const))

private theorem diagonal_null : volume {p : Point 2 | p 0 = p 1} = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
  have sub : {p : Point 2 | p 0 = p 1} ⊆ Matrix.toLin' A '' univ := by
    intro p hp
    change p 0 = p 1 at hp
    refine ⟨p, mem_univ _, ?_⟩
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp]
  apply measure_mono_null sub
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [A]

private theorem lower_double : volume lowerTriangle + volume lowerTriangle = 1 := by
  let upper : Set (Point 2) := {p | 0 < p 0 ∧ p 0 < p 1 ∧ p 1 < 1}
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have swap (p : Point 2) : Matrix.toLin' A p = ![p 1, p 0] := by
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have rev : upper = Matrix.toLin' A '' lowerTriangle := by
    ext p
    constructor
    · intro hp
      refine ⟨![p 1, p 0], hp, ?_⟩
      rw [swap]
      funext i
      fin_cases i <;> rfl
    · rintro ⟨u, hu, rfl⟩
      rw [swap]
      exact hu
  have equal : volume upper = volume lowerTriangle := by
    rw [rev, Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_fin_two]
    simp [A]
  have disj : Disjoint upper lowerTriangle :=
    disjoint_left.mpr fun _ hp hq => hp.2.1.not_ge hq.2.1.le
  have part : upper ∪ lowerTriangle =
      (univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1) \ {p | p 0 = p 1} := by
    ext p
    simp only [upper, lowerTriangle, mem_union, mem_ofPred_eq, mem_sdiff, mem_pi, mem_univ,
      forall_const, Fin.forall_fin_two, mem_Ioo]
    grind
  calc
    _ = volume upper + volume lowerTriangle := by rw [equal]
    _ = volume (upper ∪ lowerTriangle) := (measure_union disj lower_open.measurableSet).symm
    _ = 1 := by
      rw [part, measure_sdiff_null diagonal_null,
        Real.volume_pi_Ioo (a := fun _ => 0) (b := fun _ => 1)]
      simp

private theorem lower_finite : volume lowerTriangle < ⊤ := by
  exact lt_of_le_of_lt (le_add_self.trans_eq lower_double) ENNReal.one_lt_top

private def chordMatrix (x y z : Point 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i => ![y i - x i, z i - y i]

/-- In the lower triangle the barycentric coordinates are 1 − u, u − v, v. -/
private theorem face_image (x y z : Point 2) :
    openFace x y z = (fun p => x + p) '' (Matrix.toLin' (chordMatrix x y z) '' lowerTriangle) := by
  have act (u : Point 2) : x + Matrix.toLin' (chordMatrix x y z) u =
      (1 - u 0) • x + (u 0 - u 1) • y + u 1 • z := by
    funext i
    simp [chordMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  ext p
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    refine ⟨_, ⟨![b + c, c], ⟨hc, show c < b + c by linarith,
      show b + c < 1 by linarith⟩, rfl⟩, ?_⟩
    exact (act ![b + c, c]).trans (by simp [show 1 - (b + c) = a by linarith])
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, _, _, sub_pos.mpr hu.2.2, sub_pos.mpr hu.2.1, hu.1, by ring, (act u).symm⟩

theorem measurable_openFace (x y z : Point 2) : MeasurableSet (openFace x y z) := by
  let : LocallyCompactSpace lowerTriangle := lower_open.locallyCompactSpace
  have hs : IsSigmaCompact lowerTriangle := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, compact, hK⟩ :=
    hs.image (Matrix.toLin' (chordMatrix x y z)).continuous_of_finiteDimensional
  rw [face_image, image_add_left, ← hK]
  exact (MeasurableSet.iUnion fun i => (compact i).measurableSet).preimage
    (measurable_const.add measurable_id)

private theorem volume_openFace (x y z : Point 2) :
    volume (openFace x y z) = ENNReal.ofReal |turn x y z| * volume lowerTriangle := by
  have hd : (chordMatrix x y z).det = turn x y z := by
    simp [Matrix.det_fin_two, chordMatrix, turn]
    ring
  rw [face_image, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', hd]

theorem volume_openFace_lt_top (x y z : Point 2) : volume (openFace x y z) < ⊤ := by
  rw [volume_openFace]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top lower_finite

theorem area_openFace (ht : 0 < turn x y z) :
    (volume (openFace x y z)).toReal = turn x y z / 2 := by
  have half : (volume lowerTriangle).toReal = 1 / 2 := by
    have h := congrArg ENNReal.toReal lower_double
    rw [ENNReal.toReal_add lower_finite.ne lower_finite.ne, ENNReal.toReal_one] at h
    linarith
  rw [volume_openFace, ENNReal.toReal_mul, abs_of_pos ht, ENNReal.toReal_ofReal ht.le, half]
  ring

variable {P : PeriodicCover 2} {ι : Type*} [Fintype ι]

private theorem count_le_one (W : ι → Set (Point 2))
    (hd : ∀ i j (u v : P.periods) t, u.val + t ∈ W i → v.val + t ∈ W j → i = j ∧ u = v)
    (t : Point 2) : (∑ i, count P (W i) t) ≤ 1 := by
  have zero (i : ι) (h : ∀ u : P.periods, u.val + t ∉ W i) : count P (W i) t = 0 := by
    simp [count, h]
  by_cases h : ∃ i, ∃ u : P.periods, u.val + t ∈ W i
  · obtain ⟨i, u, hu⟩ := h
    rw [Finset.sum_eq_single i]
    · unfold count
      rw [tsum_eq_single u, indicator_of_mem hu]
      intro v hv
      exact indicator_of_notMem (fun h => hv (hd i i v u t h hu).2) _
    · exact fun j _ hj => zero j fun v h => hj (hd j i v u t h hu).1
    · simp
  · push Not at h
    simp [fun i => zero i (h i)]

/-- If a translate of a point belongs to at most one region, with a unique
period and index, then the total area fits within one period cell. -/
theorem sum_area_le_cell (W : ι → Set (Point 2)) (hw : ∀ i, MeasurableSet (W i))
    (hd : ∀ i j (u v : P.periods) t, u.val + t ∈ W i → v.val + t ∈ W j → i = j ∧ u = v) :
    (∑ i, (volume (W i)).toReal) ≤ (volume P.cell).toReal := by
  have le : (∑ i, volume (W i)) ≤ volume P.cell := by
    calc
      _ = ∫⁻ t in P.cell, ∑ i, count P (W i) t := by
        rw [lintegral_finsetSum _ (fun i _ => measurable_count P (hw i))]
        exact Finset.sum_congr rfl fun i _ => (integral_count P (hw i)).symm
      _ ≤ ∫⁻ _ in P.cell, (1 : ℝ≥0∞) := lintegral_mono (count_le_one W hd)
      _ = _ := by rw [setLIntegral_const, one_mul]
  rw [← ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top P.finite.ne le))]
  exact ENNReal.toReal_mono P.finite.ne le

end SquarePacking.Piercing.Planar
