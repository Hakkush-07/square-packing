module

public import SquarePacking.WastedSpace.Transition.Slits
public import SquarePacking.WastedSpace.SharpWaste.AngleBranch
public import SquarePacking.WastedSpace.SharpWaste.Translations
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing lattice cells near larger tilts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

variable {k n : ℕ} {r t R μ : ℝ} {a b : ℝ → ℝ}

def clear (P : Packing (Fin n) (k + r) (k + r)) (μ R : ℝ) (p : Point) :=
  ∀ j, (box p R ∩ (P.pinwheelCompletion j).closedTile).Nonempty →
    (P.pinwheelCompletion j).inclination < μ

/-- Use the union of whole cells on which every point is clear. -/
def clearCells (P : Packing (Fin n) (k + r) (k + r)) (μ R : ℝ) : Set Point :=
  ⋃ i, ⋃ (_ : ∀ p ∈ ((integerGrid (k + 1) (k + 1)).tile i).closedTile, clear P μ R p),
    ((integerGrid (k + 1) (k + 1)).tile i).closedTile

theorem measurable_clearCells (P : Packing (Fin n) (k + r) (k + r)) (μ R : ℝ) :
    MeasurableSet (clearCells P μ R) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    ((integerGrid (k + 1) (k + 1)).tile i).isClosed_closedTile.measurableSet

theorem clear_of_mem {P : Packing (Fin n) (k + r) (k + r)} {p : Point}
    (h : p ∈ clearCells P μ R) : clear P μ R p := by
  obtain ⟨_,good,mem⟩ := mem_iUnion₂.mp h
  exact good p mem

private theorem through {x y : Point} {u v : ℝ} (p : Point)
    (hx : x ∈ box p u) (hy : y ∈ box p v) : x ∈ box y (u + v) := by
  obtain ⟨a,b⟩ := mem_box_iff.mp hx
  obtain ⟨c,d⟩ := mem_box_iff.mp hy
  rw [abs_sub_comm] at c d
  exact mem_box_iff.mpr ⟨(abs_sub_le _ p.1 _).trans (add_le_add a c),
    (abs_sub_le _ p.2 _).trans (add_le_add b d)⟩

private theorem across {p z : Point} (g : UnitSquare) (hp : p ∈ g.closedTile)
    (hz : z ∈ g.closedTile) : p ∈ box z 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact through g.center (disk_subset_box _ _ (g.closedTile_subset_disk hp))
    (disk_subset_box _ _ (g.closedTile_subset_disk hz))

/-- The cost is uniform on the entire cell of any removed low point.
The estimate uses angular diameter on a box, with no factor proportional
to the distance between the two tiles. -/
theorem removed_cost :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r t R μ : ℝ}, 0 ≤ r → 2 * t ≤ μ → 0 ≤ R →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (p : Point), p ∈ lowCells P t →
      p ∉ clearCells P μ R → ∀ i, p ∈ ((integerGrid (k + 1) (k + 1)).tile i).closedTile →
      ∀ z ∈ ((integerGrid (k + 1) (k + 1)).tile i).closedTile,
      μ ≤ C * boxWaste P.pinwheelCompletion z (R + 6) := by
  obtain ⟨C,pc,diam⟩ := exists_orientationDist_box_bound.{0}
  refine ⟨2 * C, by positivity, ?_⟩
  intro k n r t R μ hr sep pos P p low bad i hp z hz
  let G := integerGrid (k + 1) (k + 1)
  let Q := P.pinwheelCompletion
  have miss : ¬ ∀ y ∈ (G.tile i).closedTile, clear P μ R y :=
    fun good => bad (mem_iUnion₂.mpr ⟨i,good,hp⟩)
  unfold clear at miss
  push Not at miss
  obtain ⟨y,hy,j,⟨w,wy,wj⟩,high⟩ := miss
  obtain ⟨l,⟨m,⟨x,xl,xm⟩,small⟩,pl⟩ := mem_iUnion₂.mp low
  have a' : (Q j).closedTile ⊆ box z (R + 6) := by
    have h := through y wy (across (G.tile i) hz hy)
    exact tile_inside_box (by linarith : R + 2 + 2 ≤ R + 6) _ ⟨w,h,wj⟩
  have b' : (Q m).closedTile ⊆ box z (R + 6) := by
    have h := through p (across (G.tile l) xl pl) (across (G.tile i) hz hp)
    exact tile_inside_box (by linarith : 2 + 2 + 2 ≤ R + 6) _ ⟨x,h,xm⟩
  have hd := P.pinwheelCompletion_disjoint (by positivity) (by positivity)
  have h := (abs_inclination_sub_le (Q j) (Q m)).trans
    (diam Q hd z (by positivity : 0 < R + 6) j m a' b')
  unfold Q at h
  linarith only [(abs_le.mp h).2,small,high,sep]

private theorem slit_area (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (E : Set Point) (m : MeasurableSet E)
    (sub : E ⊆ AboveInt.slitSet r) (x y : ℝ) :
    (∫ z in Icc x (x + 1) ×ˢ Icc y (y + 1), E.indicator (fun _ => (1 : ℝ)) z) ≤
      4 * r := by
  have u := Integrable.mul_prod (integrable_signal r x (x + 1)).abs
    (integrableOn_const (C := (1 : ℝ)) (s := Icc y (y + 1)) (μ := volume) measure_Icc_lt_top.ne)
  have v := Integrable.mul_prod (integrableOn_const (C := (1 : ℝ)) (s := Icc x (x + 1))
    (μ := volume) measure_Icc_lt_top.ne) (integrable_signal r y (y + 1)).abs
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have bound (z : Point) : E.indicator (fun _ => (1 : ℝ)) z ≤
      |signal r z.1| * 1 + 1 * |signal r z.2| := by
    by_cases h : z ∈ E
    · rw [indicator_of_mem h]
      rcases sub h with a' | b'
      · have e : signal r z.1 = 1 := by simp [signal, retainedWeight, a'.not_ge]
        rw [e, abs_one]; linarith [abs_nonneg (signal r z.2)]
      have e : signal r z.2 = 1 := by simp [signal, retainedWeight, b'.not_ge]
      rw [e, abs_one]; linarith [abs_nonneg (signal r z.1)]
    rw [indicator_of_notMem h]; positivity
  apply (integral_mono ((integrable_const _).indicator m) (u.add v) bound).trans
  simp only [Pi.add_apply, integral_add u v, integral_prod_mul (fun t => |signal r t|)
    (fun _ => (1 : ℝ)), integral_prod_mul (fun _ => (1 : ℝ)) (fun t => |signal r t|),
    (signal_period hr hu x).2, (signal_period hr hu y).2, setIntegral_const, measureReal_def,
    Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  linarith

/-- The loss of slit area when imposing clearance grows quadratically
with the radius, through the multiplicity of a square of half-side R+6. -/
theorem clearance_loss :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r t R μ : ℝ}, 0 ≤ r → r ≤ 1 / 2 →
    2 * t ≤ μ → 0 < μ → 0 ≤ R → ∀ (P : Packing (Fin n) (k + r) (k + r))
    (E : Set Point), MeasurableSet E → E ⊆ AboveInt.slitSet r →
    E ⊆ lowCells P t → E ⊆ (clearCells P μ R)ᶜ →
    volume.real E ≤ C * r * (R + 6) ^ 2 * P.waste / μ := by
  obtain ⟨C,pc,price⟩ := removed_cost
  refine ⟨16 * C * (diskArea 10).toReal + 1, by positivity, ?_⟩
  intro k n r t R μ hr hu sep pm pos P E me slit low bad
  let G := integerGrid (k + 1) (k + 1)
  let b := ((k + 1 : ℕ) : ℝ)
  let f := E.indicator (fun _ => (1 : ℝ))
  let g := fun z => boxWaste P.pinwheelCompletion z (R + 6)
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have fin : volume (rect b b) ≠ ⊤ := by rw [Packing.volume_rect hb]; simp
  have fi : IntegrableOn f (rect b b) := (integrableOn_const fin).indicator me
  have hw := P.waste_nonneg hl hl
  have eq := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨gi,area⟩ := integral_boxWaste P.pinwheelCompletion
    (eq.trans_ne ENNReal.ofReal_ne_top) (by positivity : 0 ≤ R + 6)
  rw [eq, ENNReal.toReal_ofReal hw] at area
  have nn (z : Point) : 0 ≤ g z := boxWaste_nonneg ..
  have each (i) : μ * (∫ z in (G.tile i).closedTile, f z) ≤
      4 * r * C * ∫ z in (G.tile i).closedTile, g z := by
    have small : (∫ z in (G.tile i).closedTile, f z) ≤ 4 * r := by
      let j : ℤ × ℤ := (i.1.val, i.2.val)
      change (∫ z in (gridSquare j).closedTile, f z) ≤ _
      rw [gridSquare_closed]
      exact slit_area hr hu E me slit _ _
    by_cases hit : ∃ p ∈ (G.tile i).closedTile, p ∈ E
    · obtain ⟨p,hp,h⟩ := hit
      have bd := setIntegral_mono_on (integrableOn_const (by simp :
        volume (G.tile i).closedTile ≠ ⊤)) (gi.integrableOn.const_mul C)
        (G.tile i).isClosed_closedTile.measurableSet (fun z hz => price hr sep pos P p
          (low h) (bad h) i hp z hz)
      rw [setIntegral_const, measureReal_def, UnitSquare.volume_closedTile, ENNReal.toReal_one,
        one_smul, integral_const_mul] at bd
      apply (mul_le_mul_of_nonneg_left small pm.le).trans
      rw [mul_assoc, mul_comm μ]
      exact mul_le_mul_of_nonneg_left bd (by positivity)
    have zero : (∫ z in (G.tile i).closedTile, f z) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact fun p hp => indicator_of_notMem (fun h => hit ⟨p,hp,h⟩) _
    rw [zero, mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg nn)
  have est := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [← Finset.mul_sum, ← Finset.mul_sum] at est
  have empty : volume G.uncovered = 0 := by
    rw [G.volume_uncovered hb]
    simp [Packing.waste, Nat.cast_add]
  have split (w : Point → ℝ) (wi : IntegrableOn w (rect b b)) :
      (∫ z in rect b b, w z) = ∑ i, ∫ z in (G.tile i).closedTile, w z := by
    have u := integral_uncovered_eq_sub_tiles G wi
    rw [setIntegral_measure_zero _ empty] at u
    exact sub_eq_zero.mp u.symm
  rw [← split f fi, ← split g gi.integrableOn] at est
  have sub : E ⊆ rect b b := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_iUnion₂.mp (low hz)
    exact G.contained i h
  unfold f at est
  rw [setIntegral_indicator me, inter_eq_right.mpr sub, setIntegral_const, smul_eq_mul,
    mul_one] at est
  have cost := setIntegral_le_integral gi (ae_of_all _ nn) (s := rect b b)
  change (∫ z in rect b b, g z) ≤ (∫ z, g z) at cost
  change (∫ z, g z) = _ at area
  rw [area] at cost
  rw [le_div_iff₀ pm, mul_comm _ μ]
  apply est.trans
  apply (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 4 * r * C)).trans
  linarith only [mul_nonneg (mul_nonneg hr (sq_nonneg (R + 6))) hw]

end SquarePacking.WastedSpace.Transition
