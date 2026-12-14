module

public import SquarePacking.Transport.SectionGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Integrating a periodic function on a rotated unit square

The concentric open square of side `cos θ` embeds modulo the integer lattice.
Its complement in the tile has area `sin² θ`. This controls the integration
error even for discontinuous masks.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Pointwise

namespace SquarePacking.WastedSpace.GridTile

private def shifts : (ℤ × ℤ) →+ Point where
  toFun z := ((z.1 : ℝ), (z.2 : ℝ))
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp

private abbrev cell : Set Point := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

private theorem cell_fundamental : IsAddFundamentalDomain shifts.range cell volume := by
  apply IsAddFundamentalDomain.mk' (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
  intro x
  let index := (⌊x.1⌋, ⌊x.2⌋)
  let v : shifts.range := ⟨shifts index, ⟨_, rfl⟩⟩
  have red (t : ℝ) (i : ℤ) : -(i : ℝ) + t ∈ Ico (0 : ℝ) 1 ↔ ⌊t⌋ = i := by
    rw [mem_Ico, Int.floor_eq_iff]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  refine ⟨-v, ⟨(red ..).mpr rfl, (red ..).mpr rfl⟩, ?_⟩
  intro w hw
  obtain ⟨ij, hij⟩ := (-w).property
  have eqv : -(shifts ij) = (w : Point) := by simp [hij]
  change (w : Point) + x ∈ cell at hw
  rw [← eqv] at hw
  have h : index = ij := Prod.ext ((red ..).mp hw.1) ((red ..).mp hw.2)
  exact Subtype.ext (eqv.symm.trans (congrArg (fun z => -shifts z) h.symm))

private def core (q : UnitSquare) : Set Point :=
  let c := Real.cos q.angle
  q.coord ⁻¹' (Ioo (-c / 2) (c / 2) ×ˢ Ioo (-c / 2) (c / 2))

private theorem core_measurable (q : UnitSquare) : MeasurableSet (core q) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).preimage q.continuous_coord.measurable

private theorem core_subset (q : UnitSquare) : core q ⊆ q.closedTile := by
  intro x hx
  rcases hx with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  have hc := Real.cos_le_one q.angle
  exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

private theorem core_volume (q : UnitSquare) (hc : 0 ≤ Real.cos q.angle) :
    volume.real (core q) = Real.cos q.angle ^ 2 := by
  rw [core, measureReal_def, q.measurePreserving_coord.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Strict intrinsic coordinate differences in the core exclude all nonzero integer
translations. A difference of squared length less than two can only be an axial
unit vector, and one intrinsic component of that vector has magnitude `cos θ`. -/
private theorem core_lattice_injective (q : UnitSquare) {p : Point} {i j : ℤ}
    (hp : p ∈ core q) (hp' : (p.1 + i, p.2 + j) ∈ core q) : i = 0 ∧ j = 0 := by
  let c := Real.cos q.angle
  let s := Real.sin q.angle
  let r := (i : ℝ) * c + (j : ℝ) * s
  let t := -(i : ℝ) * s + (j : ℝ) * c
  have h₁ : |r| < c ∧ |t| < c := by
    rcases hp with ⟨⟨hx, hx'⟩, hy, hy'⟩
    rcases hp' with ⟨⟨hu, hu'⟩, hv, hv'⟩
    dsimp only [UnitSquare.coord] at hx hx' hy hy' hu hu' hv hv'
    dsimp [r, t, c, s]
    rw [abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  have hc := (abs_nonneg r).trans h₁.1.le
  have hd : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 < 2 := calc
    _ = r ^ 2 + t ^ 2 := by
      dsimp [r, t, c, s]
      linear_combination -((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * Real.sin_sq_add_cos_sq q.angle
    _ < c ^ 2 + c ^ 2 := by
      simpa only [sq_abs] using add_lt_add
        ((sq_lt_sq₀ (abs_nonneg _) hc).mpr h₁.1) ((sq_lt_sq₀ (abs_nonneg _) hc).mpr h₁.2)
    _ ≤ 2 := by nlinarith [pow_le_pow_left₀ hc (Real.cos_le_one q.angle) 2]
  have hn : i ^ 2 + j ^ 2 < 2 := by exact_mod_cast hd
  have haxis : (i = 0 ∧ j = 0) ∨
      (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = -1) := by
    have hi : -1 ≤ i ∧ i ≤ 1 := by constructor <;> nlinarith [sq_nonneg j]
    have hj : -1 ≤ j ∧ j ≤ 1 := by constructor <;> nlinarith [sq_nonneg i]
    obtain ⟨_, _⟩ := hi
    obtain ⟨_, _⟩ := hj
    interval_cases i <;> interval_cases j <;> norm_num at *
  rcases haxis with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  all_goals simp [r, t, abs_of_nonneg hc] at h₁

/-- A set whose integer translates are disjoint collects at most one cell's mass. -/
theorem integral_lattice_injective_le {S : Set Point} (ms : MeasurableSet S)
    (inj : ∀ {p : Point} {i j : ℤ}, p ∈ S → (p.1 + i, p.2 + j) ∈ S → i = 0 ∧ j = 0)
    {f : Point → ℝ}
    (per : ∀ (i j : ℤ) (z : Point), f (z.1 + i, z.2 + j) = f z)
    (hf₀ : ∀ z, 0 ≤ f z) (hi : IntegrableOn f (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
    (hq : IntegrableOn f S) : ∫ z in S, f z ≤ ∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f z := by
  let G := shifts.range
  have : Countable G := Set.countable_range shifts
  have : VAddInvariantMeasure shifts.range Point volume := ⟨fun g S hS => by
    exact ((measurePreserving_add_left (volume : Measure ℝ) g.val.1).prod
      (measurePreserving_add_left (volume : Measure ℝ) g.val.2)).measure_preimage
        hS.nullMeasurableSet⟩
  let piece (g : G) := (g +ᵥ S) ∩ cell
  have hper (g : G) (z : Point) : f (g +ᵥ z) = f z := by
    obtain ⟨ij, hij⟩ := g.property
    change f ((g : Point) + z) = _
    rw [← hij, add_comm]
    exact per ij.1 ij.2 z
  have disj : Pairwise (Function.onFun Disjoint piece) := by
    intro g h hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨⟨p, hp, hpz⟩, _⟩ ⟨⟨p', hp', hp'z⟩, _⟩
    obtain ⟨ij, hij⟩ := (g - h).property
    have he : p' = p + shifts ij := by
      change (g : Point) + p = z at hpz
      change (h : Point) + p' = z at hp'z
      rw [hij, AddSubgroup.coe_sub]
      apply add_left_cancel (a := (h : Point))
      calc
        (h : Point) + p' = (g : Point) + p := hp'z.trans hpz.symm
        _ = _ := by abel
    have mem : p + shifts ij ∈ S := he ▸ hp'
    obtain ⟨hi, hj⟩ := inj (i := ij.1) (j := ij.2) hp mem
    have : shifts ij = 0 := by ext <;> simp [shifts, hi, hj]
    exact hne (sub_eq_zero.mp (Subtype.ext (hij.symm.trans this)))
  have meas (g : G) : MeasurableSet (piece g) :=
    (ms.const_vadd _).inter (measurableSet_Ico.prod measurableSet_Ico)
  have sub : ⋃ g, piece g ⊆ cell := iUnion_subset fun _ => inter_subset_right
  rw [cell_fundamental.setIntegral_eq_tsum' hq]
  simp_rw [hper]
  change (∑' g : G, ∫ z in piece g, f z) ≤ _
  rw [← integral_iUnion meas disj (hi.mono_set sub)]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall hf₀) sub.eventuallySubset

/-- A lattice-injective set of unit area integrates every bounded
nonnegative periodic weight exactly as a full period. -/
theorem integral_lattice_injective_eq {S : Set Point} (ms : MeasurableSet S) (area : volume S = 1)
    (inj : ∀ {p : Point} {i j : ℤ}, p ∈ S → (p.1 + i, p.2 + j) ∈ S → i = 0 ∧ j = 0)
    {f : Point → ℝ} (mf : Measurable f)
    (per : ∀ (i j : ℤ) (z : Point), f (z.1 + i, z.2 + j) = f z)
    (hf : ∀ z, 0 ≤ f z) {M : ℝ} (bound : ∀ z, f z ≤ M) :
    ∫ z in S, f z = ∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f z := by
  have cellArea : volume cell = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  have hi {T : Set Point} (a : volume T = 1) : IntegrableOn f T :=
    IntegrableOn.of_bound (a ▸ ENNReal.one_lt_top) mf.aestronglyMeasurable M
      (ae_of_all _ fun z => by simpa only [Real.norm_of_nonneg (hf z)] using bound z)
  have hc {T : Set Point} (a : volume T = 1) : IntegrableOn (fun _ : Point => M) T :=
    integrableOn_const (a ▸ ENNReal.one_ne_top)
  apply le_antisymm (integral_lattice_injective_le ms inj per hf (hi cellArea) (hi area))
  have comp := integral_lattice_injective_le ms inj (f := fun z => M - f z)
    (fun i j z => by rw [per i j z]) (fun z => sub_nonneg.mpr (bound z))
    ((hc cellArea).sub (hi cellArea)) ((hc area).sub (hi area))
  change (∫ z in S, M - f z) ≤ ∫ z in cell, M - f z at comp
  rw [integral_sub (hc area) (hi area), integral_sub (hc cellArea) (hi cellArea)] at comp
  simpa only [setIntegral_const, measureReal_def, area, cellArea, ENNReal.toReal_one, one_smul,
    sub_le_sub_iff_left] using comp

/-- The loss of a nonnegative bounded periodic test on any unit tile is at most
its supremum times the area removed in passing to the lattice-injective core. -/
theorem periodic_tile_deficit_le (q : UnitSquare) {f : Point → ℝ} {M : ℝ}
    (per : ∀ (i j : ℤ) (z : Point), f (z.1 + i, z.2 + j) = f z)
    (hf : Measurable f) (h₀ : ∀ z, 0 ≤ f z) (hM : ∀ z, f z ≤ M) :
    (∫ z in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f z) - (∫ z in q.closedTile, f z) ≤
      M * q.inclination ^ 2 := by
  let Q := q.canonical
  let c := Real.cos q.signedAngle
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [← Real.cos_abs, q.abs_signedAngle]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [q.inclination_nonneg, Real.pi_pos],
      by linarith [q.inclination_le, Real.pi_pos]⟩
  have hcell : volume cell = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  have hQ := core_subset Q
  have int {S : Set Point} (hs : volume S < ⊤) : IntegrableOn f S :=
    IntegrableOn.of_bound hs hf.aestronglyMeasurable M
      (ae_of_all _ fun z => by simpa [Real.norm_of_nonneg (h₀ z)] using hM z)
  have iC := int (hcell ▸ ENNReal.one_lt_top)
  have iQ := int (Q.volume_closedTile ▸ ENNReal.one_lt_top)
  have iK := iQ.mono_set hQ
  have wC : IntegrableOn (fun _ : Point => M) cell :=
    integrableOn_const (hcell ▸ ENNReal.one_ne_top)
  have wK : IntegrableOn (fun _ : Point => M) (core Q) :=
    (integrableOn_const (C := M) (Q.volume_closedTile ▸ ENNReal.one_ne_top)).mono_set hQ
  have gain := integral_lattice_injective_le (core_measurable Q) (core_lattice_injective Q)
    (f := fun z => M - f z)
    (fun i j z => by rw [per i j z]) (fun z => sub_nonneg.mpr (hM z)) (wC.sub iC) (wK.sub iK)
  rw [integral_sub wK iK, integral_sub wC iC, setIntegral_const, setIntegral_const,
    core_volume Q hc, measureReal_def, hcell, ENNReal.toReal_one, one_smul, smul_eq_mul] at gain
  have subset := setIntegral_mono_set iQ (Filter.Eventually.of_forall h₀) hQ.eventuallySubset
  have hs : (Real.sin q.signedAngle) ^ 2 ≤ q.inclination ^ 2 := by
    simpa only [← q.abs_signedAngle, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := q.signedAngle)) 2
  have angle : 1 - c ^ 2 ≤ q.inclination ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq q.signedAngle]
  have hM₀ := (h₀ 0).trans (hM 0)
  change c ^ 2 * M - _ ≤ _ at gain
  change (∫ z in cell, f z) - _ ≤ _
  rw [← q.closedTile_canonical]
  linarith only [gain, subset, mul_le_mul_of_nonneg_left angle hM₀]

end SquarePacking.WastedSpace.GridTile
