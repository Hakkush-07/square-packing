module

public import SquarePacking.WastedSpace.SharpWaste.Charging.NormalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local normal coordinates and the visible holes

Bound the integral of vacant line lengths by the radius-ten
hole area in the original physical coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι}

theorem physical_volume (d : TransportDirection) :
    MeasurePreserving d.physical volume volume where
  measurable := d.physical.continuous.measurable
  map_eq := by
    ext U h
    rw [Measure.map_apply d.physical.continuous.measurable h, d.volume_preimage_physical]

theorem integral_physical (d : TransportDirection) (g : Point → ℝ) :
    (∫ x, g (d.physical x)) = ∫ y, g y :=
  (physical_volume d).integral_comp d.physical.toHomeomorph.measurableEmbedding g

theorem side_near (hx : x ∈ side p.1) (hy : y ∈ side p.2) (d : TransportDirection) :
    d.physical (x, y) ∈ disk (d.physical p) 1 := by
  let e := Complex.equivRealProdCLM.symm
  have h : dist (x, y) p ≤ 1 / 50 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]),
      abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])⟩
  rw [← d.physical.dist_map, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
  change dist (e _) (e _) < _
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_le_add h.1 h.2).trans_lt (by norm_num))

theorem box_measure (p : Point) :
    (volume.restrict (side p.1)).prod (volume.restrict (side p.2)) =
      volume.restrict (box p (1 / 50)) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rfl

def vacancy (tile : ι → UnitSquare) (d : TransportDirection) (q : Point) : ℝ :=
  (⋃ i, (tile i).openTile)ᶜ.indicator (fun _ => 1) (d.physical q)

theorem vacant (h : ∀ i, d.physical (x, y) ∉ (tile i).openTile) :
    vacancy tile d (x, y) = 1 := indicator_of_mem (by simpa using h) _

theorem vacancy_range (tile : ι → UnitSquare) (d : TransportDirection) (q : Point) :
    vacancy tile d q ∈ Icc 0 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) _,
    by unfold vacancy; rw [indicator]; split <;> norm_num⟩

theorem vacancy_meas (tile : ι → UnitSquare) (d : TransportDirection) :
    Measurable (vacancy tile d) :=
  (measurable_const.indicator (isOpen_iUnion fun i =>
    (tile i).isOpen_openTile).measurableSet.compl).comp d.physical.continuous.measurable

def emptyLength (tile : ι → UnitSquare) (d : TransportDirection) (p : Point) (x : ℝ) :=
  ∫ y in side p.2, vacancy tile d (x, y)

theorem length_nonneg (tile : ι → UnitSquare) (d : TransportDirection) (p : Point) (x : ℝ) :
    0 ≤ emptyLength tile d p x := integral_nonneg fun _ => (vacancy_range ..).1

theorem int_vacancy (tile : ι → UnitSquare) (d : TransportDirection) (p : Point) (x : ℝ) :
    IntegrableOn (fun y => vacancy tile d (x, y)) (side p.2) :=
  (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono'
    ((vacancy_meas tile d).comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable
    (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg (vacancy_range ..).1]; exact (vacancy_range ..).2)

theorem empty_area (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (p : Point) (d : TransportDirection) :
    IntegrableOn (emptyLength tile d p) (side p.1) ∧
      (∫ x in side p.1, emptyLength tile d p x) ≤ wasteAt tile (d.physical p) := by
  let : Countable ι := countable_tiles tile hd
  have ii : Integrable (vacancy tile d)
      ((volume.restrict (side p.1)).prod (volume.restrict (side p.2))) := by
    rw [box_measure]
    exact (integrableOn_const (C := (1:ℝ)) (compact_box _ _).measure_ne_top).mono'
      (vacancy_meas tile d).aestronglyMeasurable (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg (vacancy_range ..).1]; exact (vacancy_range ..).2)
  refine ⟨ii.integral_prod_left, ?_⟩
  let U := (⋃ i, (tile i).openTile)ᶜ
  let V := (⋃ i, (tile i).closedTile)ᶜ
  let J := disk (d.physical p) 10
  have mU : MeasurableSet U := (isOpen_iUnion fun i =>
    (tile i).isOpen_openTile).measurableSet.compl
  have eq : volume (J ∩ U) = volume (J ∩ V) := by
    apply measure_congr
    filter_upwards [ae_openTile_or_uncovered tile] with z h
    constructor
    · intro hz
      exact ⟨hz.1,h.resolve_left fun e => hz.2 (mem_iUnion.mpr e)⟩
    rintro ⟨hz,hv⟩
    refine ⟨hz, ?_⟩
    intro hu
    obtain ⟨i,m⟩ := mem_iUnion.mp hu
    exact hv (mem_iUnion.mpr ⟨i,(tile i).openTile_subset_closedTile m⟩)
  unfold emptyLength
  rw [← integral_prod (vacancy tile d) ii, box_measure]
  have e : vacancy tile d = (d.physical ⁻¹' U).indicator (fun _ => (1 : ℝ)) := by
    ext q
    by_cases h : d.physical q ∈ U
    · exact (indicator_of_mem h _).trans
        (indicator_of_mem (show q ∈ d.physical ⁻¹' U from h) (fun _ => (1 : ℝ))).symm
    exact (indicator_of_notMem h _).trans
      (indicator_of_notMem (show q ∉ d.physical ⁻¹' U from h) _).symm
  rw [e, setIntegral_indicator (mU.preimage d.physical.continuous.measurable),
    setIntegral_const, smul_eq_mul, mul_one]
  unfold wasteAt localWaste
  apply ENNReal.toReal_mono (localWaste_ne_top _ _ _)
  change _ ≤ volume (J ∩ V)
  rw [← eq, ← d.volume_preimage_physical (J ∩ U)]
  exact measure_mono fun q h =>
    ⟨disk_mono _ (by norm_num : (1 : ℝ) ≤ 10) (side_near h.1.1 h.1.2 d),h.2⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
