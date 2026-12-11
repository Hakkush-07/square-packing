module

public import SquarePacking.HypercubePacking.FaceSections
public import SquarePacking.CubePacking.Asymptotics.FaceFlux
public import SquarePacking.Transport.GridPhase
import SquarePacking.Transport.PackingPhase
import SquarePacking.Transport.PhaseTrace
import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases

/-! # The exterior grid and its boundary phase

The eight orthants tile the exterior even at noninteger side lengths. Half-open
unit intervals give unique ownership on their shared walls. The wall phases at
opposite ends of a coordinate line differ exactly over the transverse square. -/

public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking.CubicExterior

-- Rays in order: (-∞,0), (-∞,L), [0,∞), [L,∞).
/-- Rays of each of the six face orthants and the two corner orthants. -/
def rays : Fin 8 → Fin 3 → Fin 4 :=
  ![![0,1,2], ![2,0,1], ![1,2,0], ![3,2,1], ![1,3,2], ![2,1,3], ![0,0,0], ![3,3,3]]

private def allows (r : Fin 4) (b : Fin 3) : Bool :=
  match r with
  | 0 => b == 0
  | 1 => b != 2
  | 2 => b != 0
  | 3 => b == 2

private def select (b : Fin 3 → Fin 3) : Fin 8 :=
  ((List.finRange 8).find? fun a => decide (∀ j, allows (rays a j) (b j) = true)).getD 0

private theorem unique_sector : ∀ b : Fin 3 → Fin 3, ∀ a : Fin 8,
    (∀ j, allows (rays a j) (b j) = true) ↔ (¬ ∀ j, b j = 1) ∧ a = select b := by decide

private def band (L t : ℝ) : Fin 3 := if t < 0 then 0 else if t < L then 1 else 2
private def high (r : Fin 4) : Bool := r == 1 || r == 3
private def anchor (L : ℝ) (r : Fin 4) : ℝ := if high r then L else 0

private theorem band_middle {L t : ℝ} : band L t = 1 ↔ 0 ≤ t ∧ t < L := by
  by_cases ht : t < 0 <;> by_cases hL : t < L <;> simp [band, ht, hL]
  linarith

private theorem allows_iff {L t : ℝ} (hL : 0 ≤ L) (r : Fin 4) :
    allows r (band L t) = true ↔
      if 2 ≤ r then anchor L r ≤ t else t < anchor L r := by
  fin_cases r <;> by_cases ht : t < 0 <;> by_cases hx : t < L <;>
    simp [allows, band, anchor, high, ht, hx] <;> linarith

/-- One of the eight exterior charts and its allowed integer coordinate vector. -/
structure Cell where
  sector : Fin 8
  offset : Fin 3 → ℤ
  valid : ∀ j, if 2 ≤ rays sector j then 0 ≤ offset j else offset j < 0

private def origin (L : ℝ) (c : Cell) (j : Fin 3) : ℝ := anchor L (rays c.sector j) + c.offset j

/-- The physical, axis-aligned unit cube of an exterior grid cell. -/
def Cell.tile (L : ℝ) (c : Cell) : UnitCube 3 :=
  ⟨fun j => origin L c j + 1 / 2, LinearIsometryEquiv.refl ℝ _⟩

/-- The angular flux is zero on every cube of the exterior grid. -/
theorem Cell.angularFlux_eq_zero (c : Cell) (L : ℝ) (i : Fin 3) :
    (c.tile L).faceFlux (UnitCube.angularWeight i) = 0 := by
  have h (j : Fin 3) : UnitCube.angularWeight i ((c.tile L).faceNormal j) = 0 := by
    change (EuclideanSpace.single j (1 : ℝ) i) *
      Real.sqrt (1 - (EuclideanSpace.single j (1 : ℝ) i) ^ 2) = 0
    by_cases e : i = j <;> simp [PiLp.single_apply, e, Ne.symm]
  ext k
  rw [(c.tile L).faceFlux_apply]
  simp [h]

/-- Half-open cells give a pointwise partition, including along grid planes. -/
def Cell.region (L : ℝ) (c : Cell) : Set (Point 3) :=
  univ.pi fun j => Ico (origin L c j) (origin L c j + 1)

private theorem mem_region_iff {L : ℝ} {c : Cell} {p : Point 3} :
    p ∈ c.region L ↔ ∀ j, ⌊p j - anchor L (rays c.sector j)⌋ = c.offset j := by
  simp only [Cell.region, mem_univ_pi, mem_Ico, Int.floor_eq_iff, origin]
  constructor <;> intro h j <;> obtain ⟨h₁, h₂⟩ := h j <;> constructor <;> linarith

theorem Cell.openTile_subset_region (c : Cell) (L : ℝ) : (c.tile L).openTile ⊆ c.region L := by
  intro p hp
  apply mem_univ_pi.mpr
  intro j
  have h : |p j - (origin L c j + 1 / 2)| < 1 / 2 := UnitCube.mem_openTile.mp hp j
  constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]

theorem Cell.region_subset_closedTile (c : Cell) (L : ℝ) : c.region L ⊆ (c.tile L).closedTile := by
  intro p hp
  apply UnitCube.mem_closedTile.mpr
  intro j
  change |p j - (origin L c j + 1 / 2)| ≤ 1 / 2
  obtain ⟨h₁, h₂⟩ := mem_univ_pi.mp hp j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem mem_select {L : ℝ} (hL : 0 ≤ L) {c : Cell} {p : Point 3} (hp : p ∈ c.region L) :
    (¬ ∀ j, band L (p j) = 1) ∧ c.sector = select (fun j => band L (p j)) := by
  apply (unique_sector _ _).mp
  intro j
  apply (allows_iff hL _).mpr
  have h := c.valid j
  rw [← mem_region_iff.mp hp j] at h
  by_cases he : 2 ≤ rays c.sector j <;> simpa [he, Int.floor_nonneg, Int.floor_lt_zero] using h

/-- Every point outside the half-open container belongs to exactly one exterior cube
with the half-open convention. -/
theorem existsUnique_cell {L : ℝ} (hL : 0 ≤ L) (p : Point 3)
    (hp : p ∉ univ.pi fun _ => Ico 0 L) : ∃! c : Cell, p ∈ c.region L := by
  let b (j : Fin 3) := band L (p j)
  have hmid : ¬ ∀ j, b j = 1 := fun h => hp (mem_univ_pi.mpr fun j => band_middle.mp (h j))
  let a := select b
  have ha := (unique_sector b a).mpr ⟨hmid, rfl⟩
  let v (j : Fin 3) := ⌊p j - anchor L (rays a j)⌋
  have hv (j : Fin 3) : if 2 ≤ rays a j then 0 ≤ v j else v j < 0 := by
    have h := (allows_iff hL _).mp (ha j)
    by_cases he : 2 ≤ rays a j <;> simpa [he, v, Int.floor_nonneg, Int.floor_lt_zero] using h
  let c : Cell := ⟨a, v, hv⟩
  refine ⟨c, mem_region_iff.mpr (fun _ => rfl), ?_⟩
  intro d hd
  have he : d.sector = a := (mem_select hL hd).2
  have ho := mem_region_iff.mp hd
  cases d with
  | mk sector offset valid =>
    change sector = a at he
    subst sector
    have e : offset = v := funext fun j => (ho j).symm
    subst offset
    rfl

theorem exterior_tiles_disjoint {L : ℝ} (hL : 0 ≤ L) :
    Pairwise fun c d : Cell => Disjoint (c.tile L).openTile (d.tile L).openTile := by
  intro c d hcd
  apply disjoint_left.mpr
  intro p hc hd
  have hc' := c.openTile_subset_region L hc
  have hd' := d.openTile_subset_region L hd
  have hp : p ∉ univ.pi fun _ => Ico 0 L := fun h => (mem_select hL hc').1
    (fun j => band_middle.mpr (mem_univ_pi.mp h j))
  exact hcd ((existsUnique_cell hL p hp).unique hc' hd')

private theorem outer_ray : ∀ a : Fin 8, ∃ j, rays a j = 0 ∨ rays a j = 3 := by decide

private theorem closedTile_avoids_interior (c : Cell) (L : ℝ) {p : Point 3}
    (hp : p ∈ (c.tile L).closedTile) : p ∉ univ.pi (fun _ => Ioo 0 L) := by
  intro h
  obtain ⟨j, hj⟩ := outer_ray c.sector
  have hv := c.valid j
  have hc : |p j - (origin L c j + 1 / 2)| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hp j
  obtain ⟨h₁, h₂⟩ := mem_univ_pi.mp h j
  rcases hj with hj | hj
  · norm_num [hj] at hv
    have hz : (c.offset j : ℝ) ≤ -1 := by exact_mod_cast (show c.offset j ≤ -1 by omega)
    simp only [origin, hj, anchor, high] at hc
    norm_num at hc
    linarith [(abs_le.mp hc).2]
  · norm_num [hj] at hv
    have hz : 0 ≤ (c.offset j : ℝ) := by exact_mod_cast hv
    simp only [origin, hj, anchor, high] at hc
    norm_num at hc
    linarith [(abs_le.mp hc).1]

/-- The interior of an exterior cell is disjoint from each tile of the packing. -/
theorem Cell.disjoint_interior_tile {n : ℕ} {L : ℝ} (c : Cell) (P : Packing 3 (Fin n) L)
    (i : Fin n) : Disjoint (P.tile i).openTile (c.tile L).openTile := by
  have hi := interior_mono (P.contained i)
  rw [(P.tile i).interior_closedTile, container, ← pi_univ_Icc, interior_pi_set finite_univ] at hi
  simp only [interior_Icc] at hi
  exact Set.disjoint_left.mpr fun x hx hc =>
    closedTile_avoids_interior c L ((c.tile L).openTile_subset_closedTile hc) (hi hx)

/-- Adding all exterior cubes to any finite packing leaves exactly its original
uncovered volume in the whole of three-dimensional space. -/
theorem volumeReal_extended_uncovered {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (P : Packing 3 (Fin n) L) :
    volume.real ((⋃ i, (P.tile i).closedTile) ∪ (⋃ c : Cell, (c.tile L).closedTile))ᶜ =
      L ^ 3 - n := by
  let U := ((⋃ i, (P.tile i).closedTile) ∪ (⋃ c : Cell, (c.tile L).closedTile))ᶜ
  let K := univ.pi (fun _ : Fin 3 => Ioo 0 L)
  have hu : U ⊆ P.uncovered := by
    intro p hp
    constructor
    · by_contra h
      have hh : p ∉ univ.pi (fun _ => Ico 0 L) := by
        intro h'
        exact h ⟨fun j => (mem_univ_pi.mp h' j).1, fun j => (mem_univ_pi.mp h' j).2.le⟩
      obtain ⟨c, hc, _⟩ := existsUnique_cell hL p hh
      exact hp (Or.inr (mem_iUnion.mpr ⟨c, c.region_subset_closedTile L hc⟩))
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hp (Or.inl (mem_iUnion.mpr ⟨i, (P.tile i).openTile_subset_closedTile hi⟩))
  have hK : K ⊆ container 3 L := fun p hp =>
    ⟨fun j => (mem_univ_pi.mp hp j).1.le, fun j => (mem_univ_pi.mp hp j).2.le⟩
  have hwall : volume (container 3 L \ K) = 0 := by
    rw [measure_sdiff hK (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet
      (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hK))]
    simp [K, volume_container, Real.volume_pi_Ioo]
  have hl : P.uncovered \ ((container 3 L \ K) ∪ P.tileBoundaries) ⊆ U := by
    intro p hp h
    have hi : p ∈ K := by by_contra e; exact hp.2 (Or.inl ⟨hp.1.1, e⟩)
    rcases h with h | h
    · obtain ⟨i, hc⟩ := mem_iUnion.mp h
      exact hp.2 (Or.inr (mem_iUnion.mpr ⟨i, hc, fun ho => hp.1.2 (mem_iUnion.mpr ⟨i, ho⟩)⟩))
    · obtain ⟨c, hc⟩ := mem_iUnion.mp h
      exact closedTile_avoids_interior c L hc hi
  have hlo := measure_mono (μ := volume) hl
  rw [measure_sdiff_null (measure_union_null hwall P.volume_tileBoundaries)] at hlo
  have he := le_antisymm (measure_mono hu) hlo
  change (volume U).toReal = _
  rw [he]
  simpa [measureReal_def] using P.volumeReal_uncovered hL


/-- The phase on the exterior grid at the negative or positive end of a vertical
line. The grid face coordinates are the chart anchor plus an integer. -/
def endPhase (L : ℝ) (w : Point 2) (positive : Bool) : ℂ :=
  let b := Fin.cons (if positive then (2 : Fin 3) else 0) (fun j => band L (w j))
  gridPhase (anchor L (rays (select b) 0))

/-- The phase of the lower face of an actual exterior cell agrees with the designated
end trace on either exterior ray. Its upper face differs from it by one period. -/
theorem Cell.endPhase_eq {L : ℝ} (hL : 0 ≤ L) (c : Cell) {p : Point 3} (hp : p ∈ c.region L)
    (positive : Bool) (outside : if positive then L ≤ p 0 else p 0 < 0) :
    gridPhase ((c.tile L).center 0 - 1 / 2) = endPhase L (fun j => p j.succ) positive := by
  have hb : band L (p 0) = (if positive then 2 else 0) := by
    cases positive
    · change p 0 < 0 at outside
      simp [band, outside]
    · change L ≤ p 0 at outside
      simp [band, not_lt.mpr (hL.trans outside), not_lt.mpr outside]
  have he : (fun j => band L (p j)) =
      Fin.cons (if positive then 2 else 0) (fun j => band L (p j.succ)) :=
    funext fun j => Fin.cases hb (fun _ => rfl) j
  change gridPhase (origin L c 0 + 1 / 2 - 1 / 2) = _
  rw [add_sub_cancel_right, origin, gridPhase_add, gridPhase_intCast, mul_one,
    (mem_select hL hp).2, he]
  rfl

private theorem end_anchors : ∀ b : Fin 2 → Fin 3,
    let lo := high (rays (select (Fin.cons 0 b)) 0)
    let hi := high (rays (select (Fin.cons 2 b)) 0)
    if ∀ j, b j = 1 then lo = false ∧ hi = true else lo = hi := by decide

/-- The two exterior phases differ precisely on the transverse half-open square. -/
theorem endPhase_jump (L : ℝ) (w : Point 2) :
    endPhase L w true - endPhase L w false =
      (univ.pi (fun _ : Fin 2 => Ico 0 L)).indicator (fun _ => gridPhase L - 1) w := by
  classical
  let b (j : Fin 2) := band L (w j)
  have h := end_anchors b
  have hm : w ∈ univ.pi (fun _ => Ico 0 L) ↔ ∀ j, b j = 1 := by
    simp only [b, mem_univ_pi, band_middle, mem_Ico]
  by_cases hw : ∀ j, b j = 1
  · rw [ite_eq_left hw] at h
    rw [indicator_of_mem (hm.mpr hw)]
    simp only [endPhase, anchor, Bool.false_eq_true, ↓reduceIte]
    change gridPhase (if high (rays (select (Fin.cons 2 b)) 0) then L else 0) -
      gridPhase (if high (rays (select (Fin.cons 0 b)) 0) then L else 0) = _
    simp [h.1, h.2, gridPhase]
  · rw [ite_eq_right hw] at h
    rw [indicator_of_notMem (hw ∘ hm.mp)]
    simp only [endPhase, anchor, Bool.false_eq_true, ↓reduceIte]
    change gridPhase (if high (rays (select (Fin.cons 2 b)) 0) then L else 0) -
      gridPhase (if high (rays (select (Fin.cons 0 b)) 0) then L else 0) = 0
    rw [h, sub_self]

/-- Integrating the difference of the exterior traces yields the boundary phase term
in the cubic wasted-volume estimate. -/
theorem integral_endPhase_jump {L : ℝ} (hL : 0 ≤ L) :
    (∫ w : Point 2, endPhase L w true - endPhase L w false) =
      (L ^ 2 : ℝ) • (gridPhase L - 1) := by
  simp_rw [endPhase_jump]
  rw [integral_indicator_const _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
  congr 1
  rw [measureReal_def, Real.volume_pi_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [ENNReal.toReal_ofReal hL]

end SquarePacking.HypercubePacking.CubicExterior
