module

public import SquarePacking.WastedSpace.GridThreshold.StrictSign
public import SquarePacking.WastedSpace.GridThreshold.Cells
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two test regions in each grid cell

The probes have the same area and sit strictly inside the cell. On a
slightly rotated tile the errors in their masses are quadratic in its
inclination. On a tile close to a grid cell both masses are exact.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

open GridTile

/-- A square of area 1 / 10000, repeated at integer translates. -/
def probe (a : ℝ) (z : Point) : ℝ :=
  (Icc a (a + 1 / 100) ×ˢ Icc (7 / 100 : ℝ) (8 / 100)).indicator (fun _ => 1)
    (Int.fract z.1, Int.fract z.2)

def left : Point → ℝ := probe (7 / 100)
def right : Point → ℝ := probe (92 / 100)

abbrev Table := ℤ → ℤ → ℝ

def sample (T : Table) (z : Point) := T ⌊z.1⌋ ⌊z.2⌋ * (left z - right z)

def columns (k : ℕ) (i _ : ℤ) : ℝ := max 0 (min 1 ((i : ℝ) / k))

theorem columns_le (k : ℕ) (i j : ℤ) : |columns k i j| ≤ 1 := by
  rw [columns,abs_of_nonneg (le_max_left ..)]
  exact max_le zero_le_one (min_le_left ..)

def column (k : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((⌊x⌋ : ℝ) / k))
def shift (k : ℕ) (z : Point) : ℝ := column k z.1 * (left z - right z)

theorem measurable_probe (a : ℝ) : Measurable (probe a) :=
  (measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)).comp
    ((measurable_fract.comp measurable_fst).prodMk (measurable_fract.comp measurable_snd))

theorem probe_bdd (a : ℝ) (z : Point) : probe a z ∈ Icc (0 : ℝ) 1 := by
  simp only [probe, indicator, mem_Icc]
  split <;> simp

theorem table_meas (T : Table) : Measurable (fun z : Point => T ⌊z.1⌋ ⌊z.2⌋) :=
  (measurable_of_countable (Function.uncurry T)).comp
    ((Int.measurable_floor.comp measurable_fst).prodMk (Int.measurable_floor.comp measurable_snd))

theorem measurable_sample (T : Table) : Measurable (sample T) :=
  (table_meas T).mul ((measurable_probe _).sub (measurable_probe _))

theorem abs_diff (z : Point) : |left z - right z| ≤ 1 :=
  abs_le.mpr
    ⟨by unfold left right; linarith [(probe_bdd (7 / 100) z).1,(probe_bdd (92 / 100) z).2],
      by unfold left right; linarith [(probe_bdd (7 / 100) z).2,(probe_bdd (92 / 100) z).1]⟩

theorem abs_sample {T : Table} {B : ℝ} (bd : ∀ i j, |T i j| ≤ B) (z : Point) :
    |sample T z| ≤ B := by
  rw [sample,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_diff _)).trans (bd ..)

theorem int_sample {U : Set Point} (fin : volume U < ⊤) {T : Table} {B : ℝ}
    (bd : ∀ i j, |T i j| ≤ B) : IntegrableOn (sample T) U :=
  IntegrableOn.of_bound fin (measurable_sample _).aestronglyMeasurable B
    (ae_of_all _ (abs_sample bd))

theorem measurable_shift (k : ℕ) : Measurable (shift k) := measurable_sample (columns k)

theorem abs_shift (k : ℕ) (z : Point) : |shift k z| ≤ 1 := abs_sample (columns_le k) z

theorem int_shift {U : Set Point} (fin : volume U < ⊤) (k : ℕ) :
    IntegrableOn (shift k) U := int_sample fin (columns_le k)

private abbrev unitCell := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

private theorem mass {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 92 / 100) :
    (∫ z in unitCell, probe a z) = 1 / 10000 := by
  let S := Icc a (a + 1 / 100) ×ˢ Icc (7 / 100 : ℝ) (8 / 100)
  have ms : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have sub : S ⊆ unitCell := prod_mono
    (fun _ h => ⟨ha.trans h.1, by linarith [h.2]⟩)
    (fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩)
  have h : Set.EqOn (probe a) (S.indicator (fun _ => (1:ℝ))) unitCell := by
    intro z hz
    simp only [probe, Int.fract_eq_self.mpr hz.1,Int.fract_eq_self.mpr hz.2,S]
  rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) h,
    setIntegral_indicator ms, inter_eq_self_of_subset_right sub, setIntegral_const,
    smul_eq_mul, mul_one,measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by norm_num)]
  ring

theorem int_probe (a : ℝ) (q : UnitSquare) : IntegrableOn (probe a) q.closedTile :=
  IntegrableOn.of_bound (q.volume_closedTile ▸ ENNReal.one_lt_top)
    (measurable_probe _).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
        simpa [Real.norm_of_nonneg (probe_bdd a z).1] using (probe_bdd a z).2)

theorem probe_mass {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 92 / 100) (q : UnitSquare) :
    |(∫ z in q.closedTile, probe a z) - 1 / 10000| ≤ q.inclination ^ 2 := by
  have per (i j : ℤ) (z : Point) : probe a (z.1 + i, z.2 + j) = probe a z := by
    simp only [probe, Int.fract_add_intCast]
  have lo := periodic_tile_deficit_le q per (measurable_probe _) (fun z => (probe_bdd _ z).1)
    (fun z => (probe_bdd _ z).2)
  have hi := periodic_tile_deficit_le q (f := fun z => 1 - probe a z) (M := 1)
    (fun i j z => by rw [per]) (measurable_const.sub (measurable_probe _))
    (fun z => sub_nonneg.mpr (probe_bdd _ z).2)
    (fun z => sub_le_self 1 (probe_bdd _ z).1)
  have vol : volume unitCell = 1 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico]
    norm_num
  have fin : volume unitCell < ⊤ := by rw [vol]; exact ENNReal.one_lt_top
  have ic : IntegrableOn (probe a) unitCell :=
    IntegrableOn.of_bound fin (measurable_probe _).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        simpa [Real.norm_of_nonneg (probe_bdd a z).1] using (probe_bdd a z).2)
  rw [integral_sub (integrableOn_const fin.ne) ic,
    integral_sub (integrableOn_const (by rw [q.volume_closedTile]; exact ENNReal.one_ne_top))
      (int_probe _ _), setIntegral_const,setIntegral_const,measureReal_def,measureReal_def,vol,
    q.volume_closedTile] at hi
  rw [mass ha ha'] at lo hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SquarePacking.WastedSpace.OrientationThreshold
