module

import Mathlib.MeasureTheory.Measure.Real
public import SquarePacking.HypercubePacking.WallFrame
public import SquarePacking.HypercubePacking.LocalWaste

/-! # An empty slab under a nearly aligned facet

In intrinsic coordinates the central quarter of the bottom facet supports a
rectangular slab of thickness one eighth of its maximum height. A second cube
entering this slab could move along an upward axis into the first cube.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

/-- Tolerance for the wall height of a facet, uniform over all container sizes. -/
def wallTolerance (d : ℕ) : ℝ := 1 / (100 * ((d : ℝ)+1)^3)

theorem wallTolerance_pos (d : ℕ) : 0 < wallTolerance d := by unfold wallTolerance; positivity

theorem wallTolerance_small (d : ℕ) :
    wallTolerance d ≤ 1/100 ∧ d * wallTolerance d ≤ 1/100 ∧
    d * ((d : ℝ)+1) * wallTolerance d ≤ 1/100 := by
  have hd : 0 ≤ (d : ℝ) := by positivity
  unfold wallTolerance
  constructor
  · field_simp; nlinarith [sq_nonneg (d:ℝ),pow_nonneg hd 3]
  constructor <;> field_simp <;> nlinarith [sq_nonneg (d:ℝ),pow_nonneg hd 3]

namespace UnitCube

variable {d : ℕ} (q : UnitCube d)

private def slabLow (i j : Fin d) (H : ℝ) (k : Fin d) : ℝ :=
  if k = j then (if q.heightRow i j < 0 then 1/2 else -1/2-H/8) else -1/8

private def slabHigh (i j : Fin d) (H : ℝ) (k : Fin d) : ℝ :=
  if k = j then (if q.heightRow i j < 0 then 1/2+H/8 else -1/2) else 1/8

private def slab (i j : Fin d) (H : ℝ) : Set (Point d) :=
  q.coord ⁻¹' Icc (q.slabLow i j H) (q.slabHigh i j H)

private theorem volume_slab (i j : Fin d) {H : ℝ} (hH : 0 ≤ H) :
    volume.real (q.slab i j H) = (1/4 : ℝ)^(d-1) * (H/8) := by
  rw [measureReal_def,slab,q.measurePreserving_coord.measure_preimage
    measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi, ENNReal.toReal_prod]
  let w := fun k => (ENNReal.ofReal (q.slabHigh i j H k - q.slabLow i j H k)).toReal
  have hj : w j = H/8 := by
    have he : q.slabHigh i j H j - q.slabLow i j H j = H/8 := by
      by_cases h : q.heightRow i j < 0 <;> simp [slabHigh,slabLow,h]
    exact (congrArg (fun t => (ENNReal.ofReal t).toReal) he).trans
      (ENNReal.toReal_ofReal (by positivity))
  have hk (k : Fin d) (h : k ≠ j) : w k = 1/4 := by
    norm_num [w,slabHigh,slabLow,h]
  change ∏ k, w k = _
  rw [← Finset.prod_erase_mul _ w (Finset.mem_univ j),hj,
    Finset.prod_congr rfl (fun k h => hk k (Finset.mem_erase.mp h).1),Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private theorem slab_coord {i j : Fin d} {H : ℝ} {p : Point d} (hp : p ∈ q.slab i j H) :
    (-1/2-H/8 ≤ q.inwardSign i j * q.coord p j ∧ q.inwardSign i j * q.coord p j ≤ -1/2) ∧
      ∀ k, k ≠ j → |q.coord p k| ≤ 1/8 := by
  constructor
  · have hl := hp.1 j; have hu := hp.2 j
    by_cases h : q.heightRow i j < 0 <;>
      simp [slabLow,slabHigh,inwardSign,h] at hl hu ⊢ <;> constructor <;> linarith
  · intro k hk
    have hl := hp.1 k
    have hu := hp.2 k
    simp [slabLow,slabHigh,hk] at hl hu
    rw [abs_le]; constructor <;> linarith

private theorem slab_height {i j : Fin d} {p : Point d} (hp : p ∈ q.slab i j (q.wallHeight i j))
    {x : ℝ} (hq : q.closedTile ⊆ container d x) :
    0 ≤ p i ∧ p i ≤ q.wallHeight i j := by
  let a := |q.heightRow i j|
  let t := q.residualWidth i j
  let H := q.wallHeight i j
  let u := q.inwardSign i j * q.coord p j
  have ⟨h, htan⟩ := q.slab_coord hp
  have ht := q.residualWidth_le_wallHeight hq i j
  have hH : 0 ≤ H := (q.residualWidth_nonneg i j).trans ht
  have hrest := abs_le.mp (q.residual_sum_bound i j _ htan)
  have he := q.height_from_coord i p
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he
  have hcoord : q.heightRow i j*q.coord p j = a*u := by
    unfold a u
    rw [← q.inwardSign_mul_heightRow]
    nlinarith only [congrArg (· * (q.heightRow i j*q.coord p j)) (q.inwardSign_sq i j)]
  rw [hcoord] at he
  have hdef : H = q.center i + (a+t)/2 - a := by unfold H wallHeight; rw [q.sum_abs_eq_width i j]
  have h₁ := mul_le_mul_of_nonneg_left h.1 (abs_nonneg (q.heightRow i j))
  have h₂ := mul_le_mul_of_nonneg_left h.2 (abs_nonneg (q.heightRow i j))
  change a*(-1/2-H/8) ≤ a*u at h₁
  change a*u ≤ a*(-1/2) at h₂
  change t ≤ H at ht
  change -(_*t) ≤ _ ∧ _ ≤ _*t at hrest
  change _ ∧ _ ≤ H
  constructor <;> nlinarith only [he,hrest.1,hrest.2,hdef,ht,h₁,h₂,
    mul_le_mul_of_nonneg_right (q.abs_heightRow_le_one i j) hH, q.residualWidth_nonneg i j]

private theorem slab_subset_box {i j : Fin d} {x : ℝ} (hx : 1 ≤ x)
    (hq : q.closedTile ⊆ container d x) (hsmall : q.wallHeight i j ≤ wallTolerance d) :
    q.slab i j (q.wallHeight i j) ⊆ centerBox q.center (d+1) ∩ container d x := by
  intro p hp
  let H := q.wallHeight i j
  have he : H ≤ 1/100 := hsmall.trans (wallTolerance_small d).1
  have ⟨hu,htan⟩ := q.slab_coord hp
  have hu' : |q.coord p j| ≤ 1/2+H/8 := by
    have hab : |q.inwardSign i j * q.coord p j| = |q.coord p j| := by
      rw [abs_mul,q.abs_inwardSign,one_mul]
    rw [← hab,abs_le]
    change -1/2-H/8 ≤ _ ∧ _ ≤ -1/2 at hu
    constructor <;> linarith [hu.1,hu.2,
      (q.residualWidth_nonneg i j).trans (q.residualWidth_le_wallHeight hq i j)]
  have hcoord (k) : |q.coord p k| ≤ 1 := by
    rcases eq_or_ne k j with rfl|hk
    · linarith
    · linarith [htan k hk]
  have disp (l) := q.height_from_coord l p
  constructor
  · apply mem_centerBox.mpr
    intro l
    rw [disp]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin d, (1:ℝ) := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hcoord k)).trans (q.abs_heightRow_le_one l k)
      _ ≤ _ := by simp
  · have hside (l : Fin d) : 0 ≤ p l ∧ p l ≤ x := by
      rcases eq_or_ne l i with rfl|hl
      · have h := q.slab_height hp hq; exact ⟨h.1,h.2.trans (he.trans (by linarith))⟩
      let b := |q.heightRow l j|
      let t := q.residualWidth l j
      have hb : b ≤ 1/100 := (q.signed_column_error i j l hl).trans
        ((q.residualWidth_le_wallHeight hq i j).trans he)
      have ht := q.one_le_sum_abs_heightRow l
      rw [q.sum_abs_eq_width l j] at ht
      have hh := q.height_center_bounds hq l
      rw [q.sum_abs_eq_width l j] at hh
      have hu₁ := abs_le.mp (q.residual_sum_bound l j _ htan)
      have hu₂ : |q.heightRow l j*q.coord p j| ≤ b := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hcoord j)
      have hv := disp l
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hv
      change 1 ≤ b+t at ht
      change (b+t)/2 ≤ _ ∧ _ ≤ x-(b+t)/2 at hh
      change -(_*t) ≤ _ ∧ _ ≤ _*t at hu₁
      constructor <;> linarith only [hh.1,hh.2,ht,hu₁.1,hu₁.2,(abs_le.mp hu₂).1,
        (abs_le.mp hu₂).2,hv,hb]
    exact ⟨fun l => (hside l).1,fun l => (hside l).2⟩

end UnitCube

namespace Packing

variable {d : ℕ} {ι : Type*} {x : ℝ}

/-- The maximum height of a nearly seated facet is paid for by the unused
volume in a dimension-dependent neighborhood of the marked tile. -/
theorem wallHeight_le_localWaste (P : Packing d ι x) (hx : 1 ≤ x) (w : ι) (i j : Fin d)
    (hsmall : (P.tile w).wallHeight i j ≤ wallTolerance d) :
    (P.tile w).wallHeight i j ≤ (8 * (4:ℝ)^(d-1)) *
      volume.real (centerBox (P.tile w).center (d+1) ∩ P.uncovered) := by
  let q := P.tile w
  let H := q.wallHeight i j
  let D : ℝ := d
  let t := q.residualWidth i j
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have ht : t ≤ H := q.residualWidth_le_wallHeight (P.contained w) i j
  have h₀ : 0 ≤ H := (q.residualWidth_nonneg i j).trans ht
  have htol := wallTolerance_small d
  have hDH : D*H ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left hsmall hD).trans htol.2.1
  have hD₂ : D*(D+1)*t ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left (ht.trans hsmall) (mul_nonneg hD (by linarith))).trans htol.2.2
  change H ≤ _
  rcases eq_or_lt_of_le h₀ with he|hpos
  · rw [← he]; positivity
  have inc : q.slab i j H ⊆ centerBox q.center (d+1) ∩ P.uncovered := by
    intro p hp
    obtain ⟨hbox,hcon⟩ := q.slab_subset_box hx (P.contained w) hsmall hp
    refine ⟨hbox,hcon,?_⟩
    intro hh
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    let q' := P.tile k
    have ⟨hN,hother⟩ := q.slab_coord hp
    change -1/2-H/8 ≤ _ ∧ _ ≤ -1/2 at hN
    have hkne : w ≠ k := by
      rintro rfl
      have h := UnitCube.mem_openTile.mp hk j
      have hab : |q.inwardSign i j*q.coord p j| = |q.coord p j| := by
        rw [abs_mul,q.abs_inwardSign,one_mul]
      change |q.coord p j| < 1/2 at h
      rw [← hab] at h
      linarith [(abs_lt.mp h).1,hN.2]
    obtain ⟨l,hl⟩ := q'.exists_axis_height i
    let v := q'.inwardAxis i l
    let T := 3*D*H
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hstep := q'.advance_from_floor hk i l (fun z hz => (P.contained k hz).1 i) hD hl
      (q.slab_height hp (P.contained w)).2 (by linarith)
    have hdot := q.inward_component_lower i j (q'.abs_inwardAxis_apply i l)
    rw [q'.inwardAxis_height] at hdot
    change _ - (D+1)*t ≤ q.inwardSign i j*q.frame v j at hdot
    have hdot' : 1/2 ≤ D*(q.inwardSign i j*q.frame v j) := by
      nlinarith only [mul_le_mul_of_nonneg_left hdot hD,hl,hD₂]
    have hv (k) : |q.frame v k| ≤ 1 := q.abs_frame_inwardAxis q' i l k
    have hinside : p+T • v ∈ q.openTile := by
      apply UnitCube.mem_openTile.mpr
      intro k
      rw [q.coord_add_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases hne : k = j
      · subst k
        have hab (b : ℝ) : |q.inwardSign i j*b| = |b| := by
          rw [abs_mul,q.abs_inwardSign,one_mul]
        rw [← hab, abs_lt, mul_add]
        have htop := (le_abs_self _).trans ((hab (q.frame v j)).le.trans (hv j))
        dsimp [T]
        constructor
        · nlinarith only [mul_le_mul_of_nonneg_right hdot' h₀,hN.1,hpos]
        · nlinarith only [mul_le_mul_of_nonneg_left htop hT,hN.2,hDH,
            show T = 3*D*H from rfl]
      · apply (abs_add_le ..).trans_lt
        rw [abs_mul,abs_of_nonneg hT]
        have hh := mul_le_mul_of_nonneg_left (hv k) hT
        dsimp [T] at hh ⊢
        linarith only [hh,hother k hne,hDH]
    exact Set.disjoint_left.mp (P.disjoint hkne) hinside hstep
  have hvol := measureReal_mono (μ := volume) inc
    ((measure_mono inter_subset_left).trans_lt (isCompact_Icc.measure_lt_top)).ne
  rw [q.volume_slab i j h₀] at hvol
  have hr := mul_le_mul_of_nonneg_left hvol (show 0 ≤ 8*(4:ℝ)^(d-1) by positivity)
  apply le_trans _ hr
  rw [one_div, inv_pow]
  field_simp; norm_num

end Packing

end SquarePacking.HypercubePacking
