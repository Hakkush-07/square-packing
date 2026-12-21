module

public import SquarePacking.Finite.SixDeletions.Budget

/-! # Adding the central patch and four corner supplements

The four corner areas are counted with multiplicity, even on sides 14 and 15.
The layout modules construct the corrected line measures and prove their totals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace SquarePacking.Finite.SixDeletions

def patch (a b : ℝ) : Set Point :=
  Icc 5.8 (a - 5.8) ×ˢ Icc 5.8 (b - 5.8)

def band (a : ℝ) (far : Bool) : Set ℝ :=
  if far then Icc (a - 7.6) a else Icc 0 7.6

def block (a b : ℝ) (i : Bool × Bool) : Set Point := band a i.1 ×ˢ band b i.2

private theorem volume_pair {s t : Set ℝ} :
    volume.real (s ×ˢ t) = volume.real s * volume.real t := by
  simp only [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]

private theorem area_band (a : ℝ) (i : Bool) : volume.real (band a i) = 7.6 := by
  cases i <;> simp [band, Real.volume_real_Icc] <;> norm_num

private theorem area_patch {a b : ℝ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    volume.real (patch a b) = (a - 2 * 5.8) * (b - 2 * 5.8) := by
  rw [patch, volume_pair, Real.volume_real_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private theorem band_sub {a : ℝ} (ha : 14 ≤ a) (i : Bool) : band a i ⊆ Icc 0 a := by
  cases i <;> simp only [band, Bool.false_eq_true, ↓reduceIte] <;>
    apply Icc_subset_Icc <;> linarith

/-- The corrected line array, including its transpose. -/
structure Lines (L : LineTotals) (a b : ℕ) where
  μ : Measure Point
  finite : μ (rect a b) ≠ ⊤
  total : μ.real (rect a b) = L.lines a b

namespace Lines

variable {L : LineTotals} {a b : ℕ} (F : Lines L a b)

def base (S : Set Point) : ℝ :=
  F.μ.real S + scale * volume.real (S ∩ patch a b)

def charge (S : Set Point) : ℝ :=
  F.base S + ∑ i : Bool × Bool, (supplement : ℝ) * volume.real (S ∩ block a b i)

theorem base_le (S : Set Point) : F.base S ≤ F.charge S :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem block_le {q : UnitSquare} {i : Bool × Bool} (hi : q.closedTile ⊆ block a b i) :
    F.base q.closedTile + supplement ≤ F.charge q.closedTile := by
  apply add_le_add le_rfl
  have he : volume.real (q.closedTile ∩ block a b i) = 1 := by
    simp [inter_eq_left.mpr hi, measureReal_def]
  exact (show (supplement : ℝ) ≤ supplement * volume.real (q.closedTile ∩ block a b i)
    by rw [he, mul_one]).trans (Finset.single_le_sum (f := fun j =>
      (supplement : ℝ) * volume.real (q.closedTile ∩ block a b j))
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem patch_le {q : UnitSquare} (h : q.closedTile ⊆ patch a b) :
    (scale : ℝ) ≤ F.charge q.closedTile := by
  apply le_trans _ (F.base_le _)
  simp [base, inter_eq_left.mpr h, measureReal_def]

theorem charge_rect (ha : 14 ≤ a) (hb : 14 ≤ b) :
    F.charge (rect a b) = scale * ((a : ℝ) * b - 6.258339660) := by
  have ha' : (14 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (14 : ℝ) ≤ b := by exact_mod_cast hb
  have hpatch : patch a b ⊆ rect a b := by
    apply prod_mono <;> apply Icc_subset_Icc <;> linarith
  have hblock (i) : volume.real (rect a b ∩ block a b i) = 7.6 ^ 2 := by
    have sub : block a b i ⊆ rect a b := prod_mono (band_sub ha' _) (band_sub hb' _)
    rw [inter_eq_right.mpr sub, block, volume_pair, area_band, area_band, sq]
  rw [charge, base, F.total, inter_eq_right.mpr hpatch, area_patch ha' hb', ← L.mass_identity ha hb]
  simp_rw [hblock]
  simp [Finset.sum_const, mul_assoc]

/-- Realise the formula as a single measure. Restricting the sum to the board
also discards any mass of the input outside the board. -/
theorem exists_measure :
    ∃ μ : Measure Point, μ univ ≠ ⊤ ∧ μ (rect a b)ᶜ = 0 ∧
      ∀ S : Set Point, MeasurableSet S → μ.real S = F.charge (S ∩ rect a b) := by
  let extra (i : Bool × Bool) := (supplement : ℝ≥0) • volume.restrict (block a b i)
  let area := (scale : ℝ≥0) • volume.restrict (patch a b)
  have : IsFiniteMeasure (volume.restrict (patch a b)) := by
    apply isFiniteMeasure_restrict.mpr
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have (i : Bool × Bool) : IsFiniteMeasure (volume.restrict (block a b i)) := by
    have compact (x : ℝ) (j : Bool) : IsCompact (band x j) := by
      unfold band; split <;> exact isCompact_Icc
    exact isFiniteMeasure_restrict.mpr ((compact _ _).prod (compact _ _)).measure_lt_top.ne
  have (i : Bool × Bool) : IsFiniteMeasure (extra i) := by unfold extra; infer_instance
  have : IsFiniteMeasure area := by unfold area; infer_instance
  have : IsFiniteMeasure (F.μ.restrict (rect a b)) := isFiniteMeasure_restrict.mpr F.finite
  let ν := F.μ.restrict (rect a b) + area + ∑ i, extra i
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hm : MeasurableSet (rect a b) := measurableSet_Icc.prod measurableSet_Icc
  refine ⟨ν.restrict (rect a b), measure_ne_top _ _, by simp [Measure.restrict_apply hm.compl], ?_⟩
  intro S hS
  have hsum (U : Set Point) : (∑ i, extra i).real U = ∑ i, (extra i).real U := by
    simp only [measureReal_def, sum_apply]
    exact ENNReal.toReal_sum (fun i _ => measure_ne_top (extra i) U)
  rw [measureReal_restrict_apply hS, measureReal_add_apply,
    measureReal_add_apply, hsum, measureReal_restrict_apply (hS.inter hm), inter_assoc, inter_self]
  simp only [area, extra, measureReal_nnreal_smul_apply, NNReal.coe_natCast,
    measureReal_restrict_apply (hS.inter hm), charge, base]

end Lines
end SquarePacking.Finite.SixDeletions
