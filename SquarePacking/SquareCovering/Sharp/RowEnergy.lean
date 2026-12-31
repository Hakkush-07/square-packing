module

public import SquarePacking.SquareCovering.Sharp.RowScale
import Mathlib.Tactic.Linarith

/-! # Squared inclination along a straight section -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Control Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {f : Point → ℝ} {L y δ q : ℝ}

/-- Each point of the section can use any incident tile, including on overlaps.
The energy is independent of the convention for the sign of the tilt. -/
def Reads (t : Fin n → UnitSquare) (L : ℝ) (X : ℝ → Point) (v : ℝ → ℝ) : Prop :=
  Measurable v ∧ ∀ x ∈ Icc 0 L, ∃ i, X x ∈ (t i).closedTile ∧ |v x| = (t i).inclination

/-- In particular the disjoint ownership partition always gives a reading. -/
theorem exists_reading (c : Covers t (rect L L)) {X : ℝ → Point} (m : Measurable X)
    (sub : MapsTo X (Icc 0 L) (rect L L)) : ∃ v, Reads t L X v := by
  let a (i : Fin n) := (owned t L i).indicator (fun _ => (t i).inclination)
  refine ⟨fun x => ∑ i, a i (X x), Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator (measurable_owned t L i)).comp m, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (c.union_owned.symm ▸ sub hx : X x ∈ ⋃ j, owned t L j)
  refine ⟨i, (owned_subset t L i hi).2, ?_⟩
  dsimp only [a]
  rw [Finset.sum_eq_single i, indicator_of_mem hi, abs_of_nonneg (t i).inclination_nonneg]
  · exact fun j _ h => indicator_of_notMem
      (fun hj => disjoint_left.mp (owned_disjoint t L h) hj hi) _
  · simp

theorem Reads.integrable {X : ℝ → Point} {v : ℝ → ℝ} (r : Reads t L X v) :
    IntegrableOn (fun x => v x ^ 2) (Icc 0 L) := by
  apply IntegrableOn.of_bound measure_Icc_lt_top (r.1.pow_const 2).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  obtain ⟨i, _, hi⟩ := r.2 x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hi]
  exact pow_le_one₀ (t i).inclination_nonneg (inclination_le_one _)

theorem mesh_square_line (t : Fin n → UnitSquare) (L y : ℝ) :
    IntegrableOn (fun x => meshTilt t L (x, y) ^ 2) (Icc 0 L) := by
  have m : Measurable fun x : ℝ => meshTilt t L (x, y) :=
    (measurable_meshTilt t L).comp (measurable_id.prodMk measurable_const)
  apply IntegrableOn.of_bound measure_Icc_lt_top (m.pow_const 2).aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (meshTilt_range t L (x, y)).1 (meshTilt_range t L _).2

/-- A small uniform angle on the section makes the quartic remainder negligible.
The comparison only needs an integrated error, also allowing a smoothed field. -/
theorem energy_of_fee (hq : 0 < q) (hd : 0 ≤ δ) (one : δ ≤ 1)
    (tilt : ∀ x, meshTilt t L (x, y) ≤ q * δ)
    (price : (1 - 2 * q) * δ ≤ rowCost t L y)
    {E : ℝ} (compare : (∫ x in Icc 0 L, meshTilt t L (x, y) ^ 2) ≤ E + 2 * q * δ) :
    (2 - 10 * q) * δ ≤ E := by
  have im := mesh_square_line t L y
  have fee : 2 * rowCost t L y ≤ (1 + q) * (∫ x in Icc 0 L, meshTilt t L (x, y) ^ 2) := by
    rw [rowCost, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on ((fee_line t L y).const_mul 2)
      (im.const_mul (1 + q)) measurableSet_Icc
    intro x _
    have a := meshTilt_range t L (x, y)
    have b : meshTilt t L (x, y) ^ 2 ≤ q := by
      rw [sq]
      exact (mul_le_of_le_one_right a.1 a.2).trans
        ((tilt x).trans (mul_le_of_le_one_right hq.le one))
    unfold Stripe.fee
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (meshTilt t L (x, y)))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + q)
  linarith only [price, fee, mul_le_mul_of_nonneg_left compare (show 0 ≤ 1 + q by positivity),
    mul_nonneg (sq_nonneg q) hd, mul_nonneg hq.le hd]

private theorem square_loss {a b u : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u)
    (approx : a ≤ |b| + u) : a ^ 2 ≤ b ^ 2 + 2 * u := by
  have le := mul_le_mul_of_nonneg_left approx ha.1
  linarith only [le, mul_le_of_le_one_left hu ha.2, sq_nonneg (a - |b|), sq_abs b]

theorem row_energy {w : Point → ℝ} (hw : ∀ p, 0 ≤ w p) (h : Control t L f)
    (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (hq : 0 < q) (hd : 0 ≤ δ) (one : δ ≤ 1)
    (fi : Integrable (fun x => f (x, y) + w (x, y))) (cheap : row (f + w) y ≤ q * δ)
    (tilt : ∀ x, meshTilt t L (x, y) ≤ q * δ)
    (price : (1 - 2 * q) * δ ≤ rowCost t L y)
    {v : ℝ → ℝ} (iv : IntegrableOn (fun x => v x ^ 2) (Icc 0 L))
    (approx : ∀ x ∈ Icc 0 L, ∃ i, (x, y) ∈ (t i).closedTile ∧
      (t i).inclination ≤ |v x| + w (x, y)) :
    (2 - 10 * q) * δ ≤ ∫ x in Icc 0 L, v x ^ 2 := by
  apply energy_of_fee hq hd one tilt price
  have est : ∀ x ∈ Icc 0 L,
      meshTilt t L (x, y) ^ 2 ≤ v x ^ 2 + 2 * (f (x, y) + w (x, y)) := by
    intro x hx
    obtain ⟨i, hi, cmp⟩ := approx x hx
    linarith only [(abs_le.mp (h.tilt_error c hl (x, y) hi)).1,
      square_loss ⟨(t i).inclination_nonneg, inclination_le_one _⟩ (hw _) cmp]
  have im := mesh_square_line t L y
  apply (setIntegral_mono_on im (iv.add (fi.const_mul 2).integrableOn)
    measurableSet_Icc est).trans
  simp only [Pi.add_apply]
  rw [integral_add iv (fi.const_mul 2).integrableOn, integral_const_mul]
  have e := (setIntegral_le_integral (s := Icc 0 L) fi
    (ae_of_all _ fun x => add_nonneg (h.nonneg (x, y)) (hw _))).trans cheap
  linarith only [e]

end SquarePacking.SquareCovering.Sharp
