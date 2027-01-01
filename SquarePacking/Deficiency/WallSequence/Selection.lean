module

public import SquarePacking.Deficiency.WallSequence.Payment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single admissible sample with its scaled cost already paid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation
open WallEndpoints (left right)

open Sampling LocalEstimates

variable {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

private theorem width_sum {ε X : ℝ} (pe : 0 < ε) (px : 0 < X)
    {a b c d z : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (ε * X)) (hb : b ≤ ENNReal.ofReal (ε * X))
    (hc : c ≤ ENNReal.ofReal (ε * X)) (hd : d ≤ ENNReal.ofReal (2 * ε ^ 2 * X))
    (hz : z ≤ a + b + c + d / ENNReal.ofReal (2 * ε)) :
    z.toReal ≤ 4 * ε * X := by
  have quarter : d / ENNReal.ofReal (2 * ε) ≤ ENNReal.ofReal (ε * X) := by
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * ε)).ne'
      ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
    exact hd.trans_eq (by congr 1; ring)
  have all := hz.trans (add_le_add (add_le_add (add_le_add ha hb) hc) quarter)
  have h := ENNReal.toReal_mono (by finiteness) all
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h.trans_eq (by ring)

def Board.field (q : Board c) (i : Fin 4) :=
  magnitude q.P.pinwheelCompletion (q.E ^ (-1 / 12 : ℝ)) (across (direction i))

def Paid (q : Board c) (i : Fin 4) (R A T : ℝ) (m : ℕ) (G : Finset ℤ) (U B : Set ℝ) :=
  ∃ (j : ℕ) (Z : Set ℝ) (u v : ℕ → Option ℝ),
    (∀ x ∉ Z, x ∈ Icc (0 : ℝ) q.k ∧ x ∉ U ∧ x ∉ B) ∧
    Admissible (Iic (j : ℝ)) Z (q.level i) A m u ∧
    Admissible (Iic (j : ℝ))ᶜ Z (q.level i) A m v ∧
    (columns m u ++ columns m v).Pairwise (· < ·) ∧
    A * (2 * (m / (m + 1 : ℝ)) - mean m (fun a => value (captured (q.field i) R G) (u a)) -
      mean m (fun a => value (captured (q.field i) R G) (v a))) ≤ T

/-- The input widths are fixed fractions of X. B is available for
the endpoint tests and caps. U and F control the missing primitive.
Every positive mesh size works with the same tolerance. -/
theorem Limits.selection (f : Limits p i l b h) (pc : 0 < c)
    (tests : HasPassages p (direction i)) {A ξ : ℝ} (pa : 0 < A) (px : 0 < ξ) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let q := p n
      let e := q.E ^ (-1 / 3 : ℝ)
      let R := q.E / e
      let X := q.E / e ^ 2
      ∃ z ∈ band q.height q.E (far i), ∀ {U B : Set ℝ} {F G : Finset ℤ},
        MeasurableSet U → MeasurableSet B → volume U ≤ ENNReal.ofReal (ε * X) →
        volume B ≤ ENNReal.ofReal (ε * X) →
        (∫⁻ w in (Icc (0 : ℝ) q.k \ U) ×ˢ (Icc (-5 : ℝ) (q.k + 5) \ cells R F),
          ENNReal.ofReal (q.field i w ^ 2)) ≤ ENNReal.ofReal (2 * ε ^ 2 * X) →
        (∀ a ∈ F, (cell R a ∩ Icc (first z (far i)) (last q.k z (far i))).Nonempty → a ∈ G) →
        ∀ m, Paid q i R A ((l.toReal * b.toReal / 2 + ξ) / c ^ (-(8 / 3 : ℝ))) m G U B := by
  let Y := c ^ (-(8 / 3 : ℝ))
  have py : 0 < Y := Real.rpow_pos_of_pos pc _
  obtain ⟨ε, pe, pay⟩ := tolerance (l := l.toReal) (b := b.toReal) Y A px
  obtain ⟨C, pcost, select⟩ := joint_sample
  refine ⟨ε, pe, ?_⟩
  filter_upwards [f.height pc tests pe (lt_add_of_pos_right l.toReal pe),
    f.cap pc (lt_add_of_pos_right b.toReal pe), f.small pe,
    (f.scale_limit pc).eventually (primitive_small pe C),
    (f.scale_limit pc).eventually (WallEndpoints.label_scales zero_lt_one 1 1)]
    with n heights cap small primitive sizes
  intro q e R X
  obtain ⟨z, hz, j, _, leftTest, rightTest⟩ := heights
  refine ⟨z, hz, ?_⟩
  intro U B F G mu mb wu wb energy keep m
  have pos := q.positive
  have ep : 0 < e := Real.rpow_pos_of_pos pos _
  have pr : 0 < R := div_pos pos ep
  have pw : 0 < X := div_pos pos (sq_pos_of_pos ep)
  have ps := step_pos q.r
  have np : 0 ≤ q.E / q.height * (l.toReal + ε) := by positivity
  have row := (band_part pos (far i)).2.2 hz
  have inside : z ∈ Icc (0 : ℝ) q.k := ⟨row.1, row.2.trans (Nat.cast_le.mpr q.fits)⟩
  have retain : ∀ a ∈ F, (cell R a ∩ (if far i then Icc z (q.k + 5) else Icc (-5) z)).Nonempty →
      a ∈ G := by
    cases test : far i <;> simpa [first, last, test] using keep
  obtain ⟨Z, _, size, ok, mesh⟩ := select q.P q.waste sizes.1 primitive.1 sizes.2.2.1 pe
    (direction i) inside (add_nonneg pe.le ps.le) np leftTest rightTest (far i) pr mu mb retain
  obtain ⟨meas, integ, nn⟩ := q.level_data i
  obtain ⟨u, v, leftOK, rightOK, order, bound⟩ := mesh pa meas integ.integrableOn nn m
  have width := width_sum pe pw wb wu (ENNReal.ofReal_le_ofReal primitive.2) energy size
  refine ⟨j, Z, u, v, ok, leftOK, rightOK, order, bound.trans ?_⟩
  exact payment py pa np (by linarith) (scale_identity q pc _) cap width pay

end SquarePacking.Deficiency.WallSequence
