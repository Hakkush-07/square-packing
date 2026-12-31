module

public import SquarePacking.SquareCovering.Sharp.GoodPaths
public import SquarePacking.SquareCovering.Sharp.SharedSlope
public import SquarePacking.WastedSpace.SharpWaste.SectionMass
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Retaining long covering windows independently of the grid origin -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ H s r C x a b : ℝ}
  {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
  {D : ℝ → ℝ}

def longWeight := transportFactor + (diskArea 200).toReal

theorem longWeight_pos : 0 < longWeight :=
  add_pos_of_pos_of_nonneg transportFactor_pos ENNReal.toReal_nonneg

/-- Select labels before choosing the grid. The trajectory budget controls
width, while the larger radius supplies the local tilt and phase estimates. -/
theorem TransportBound.long_labels (budget : TransportBound t L δ H d F r D)
    (cv : ContDiff ℝ 1 (d.sectionVelocity (speed t L δ)))
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (sr : s ≤ r)
    (cost : (∫ y, D y) ≤ transportFactor * (n - L ^ 2 : ℝ))
    {U β : ℝ} (pu : 0 < U) (pb : 0 < β) :
    ∃ V : Set ℝ, MeasurableSet V ∧
      volume V ≤ ENNReal.ofReal (2 * U * (longWeight * (n - L ^ 2 : ℝ)) / β) ∧
      ∀ y ∉ V, ∀ a b, y ∈ Icc a b → b - a ≤ U →
        Restart.swept F (density t L 200 ∘ d.physical) a b s r ≤ β ∧
        ∀ u ∈ Icc s r, |F.position u b - F.position u a - (b - a)| ≤ β := by
  let w := density t L 200 ∘ d.physical
  have cw : Continuous w := (continuous_density ..).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  obtain ⟨idn, total⟩ := density_integral c hl 200
  have iw : Integrable w := (physical_preserves d).integrable_comp_of_integrable idn
  have mass : (∫ p, w p) = (diskArea 200).toReal * (n - L ^ 2 : ℝ) :=
    ((physical_preserves d).integral_comp (physical_emb d) _).trans total
  let M := labelMass F w s r
  have nm := labelMass_nonneg F nw s r
  obtain ⟨im, eq⟩ := section_mass F cv cw nw iw sr
  have ii : Integrable (D + M) := budget.integrable.add im
  have nn (y) : 0 ≤ (D + M) y := add_nonneg (budget.nonneg _) (nm _)
  have bound : (∫ y, (D + M) y) ≤ longWeight * (n - L ^ 2 : ℝ) := by
    rw [integral_add' budget.integrable im, longWeight, add_mul]
    exact add_le_add cost (eq.trans_le
      ((setIntegral_le_integral iw (ae_of_all _ nw)).trans_eq mass))
  obtain ⟨m, i, val⟩ := neighborhood_cost
    (budget.measurable.add (continuous_labelMass F cv cw sr).measurable) ii pu
  refine ⟨{y | β ≤ neighborhoodCost (D + M) U y}, measurableSet_le measurable_const m, ?_, ?_⟩
  · apply (tail_volume i (fun y => integral_nonneg nn) pb).trans
    rw [val]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) pb.le)
  intro y hy a b hit width
  have low : (∫ z in Icc a b, (D + M) z) ≤ β :=
    (setIntegral_mono_set ii.integrableOn (ae_of_all _ nn)
      (Eventually.of_forall (Icc_subset_Icc (by linarith [hit.2] : y - U ≤ a)
        (by linarith [hit.1] : b ≤ y + U)))).trans (le_of_not_ge hy)
  obtain ⟨ia, ea⟩ := label_mass F cv cw a b sr
  exact ⟨ea.symm.trans_le ((integral_mono ia ii.integrableOn
    (fun y => le_add_of_nonneg_left (budget.nonneg y))).trans low),
    fun _ hu => (budget.width cv (hit.1.trans hit.2) hu).trans
      ((integral_mono budget.integrable.integrableOn ii.integrableOn
        (fun y => le_add_of_nonneg_right (nm y))).trans low)⟩

/-- A retained interval contains one common trajectory on which the
character test holds at every interior time. -/
structure LongWindow (t : Fin n → UnitSquare) (L δ x C : ℝ) (d : TransportDirection)
    {s : ℝ} (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (r a b : ℝ) : Prop where
  length : b - a = x ^ 8
  inside : Icc a b ⊆ Icc 0 L
  mass : Restart.swept F (density t L 200 ∘ d.physical) a b s r ≤ 1 / x ^ 11
  width : ∀ u ∈ Icc s r, |F.position u b - F.position u a - (b - a)| ≤ 1 / x ^ 11
  flat : ∃ y ∈ Icc a b, ∀ u ∈ Icc (-10) (L + 10),
    FlatAt t L d (d.physical (F.position u y, u)) (x ^ 25) (C * x ^ 45)

theorem LongWindow.entry (keep : LongWindow t L δ x C d F r a b) :
    ∀ y ∈ Icc a b, entering L d y = entering L d a := by
  intro y hy
  have ha := keep.inside (left_mem_Icc.mpr (hy.1.trans hy.2))
  have h := keep.inside hy
  cases d <;> simp [entering, not_lt.mpr ha.1, not_lt.mpr ha.2,
    not_lt.mpr h.1, not_lt.mpr h.2]

end SquarePacking.SquareCovering.Sharp
