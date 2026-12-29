module

public import SquarePacking.Deficiency.WallPhase.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the phase comparison over all window centers

Count exceptional centers at the terminal section in its own coordinate.
The safe marginal pays for that change of variable. The averaging
interval itself need not consist of good heights. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open Spans WallShift

variable {ι : Type} {tile : ι → UnitSquare} {δ l r t y d u L a b : ℝ}
    {dir : TransportDirection} {v : Point → ℝ} {D : ℝ → ℝ} {F : TransverseFlow v l}
    {G X I : Set ℝ}

theorem move_measurable (F : TransverseFlow v l) (hv : ContDiff ℝ 1 v) (y t : ℝ) :
    Measurable (move F y t) :=
    (F.continuous_position.comp (continuous_const.prodMk
      ((continuous_iff_continuousAt.mpr fun p =>
        (F.hasFDerivAt_label hv p).continuousAt).comp (continuous_id'.prodMk
          continuous_const)))).measurable

theorem exceptional_centers (budget : EntryBudget tile δ dir F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (ht : t ∈ Icc l r)
    (nu : 0 ≤ u) (su : u ≤ 1 / 2) (mg : MeasurableSet G)
    (safe : ∀ z ∈ G, Safe F D y (1 / d) u (1 / d * u) z)
    (mx : MeasurableSet X) :
    volume (G ∩ move F y t ⁻¹' X) ≤ 3 * volume X := by
  have m := move_measurable F hv y t
  have e := safe_marginal budget hv hy mg safe nu su ht (X.indicator 1)
  rw [lintegral_indicator_one mx] at e
  change (∫⁻ z in G, (move F y t ⁻¹' X).indicator 1 z) ≤ _ at e
  rw [lintegral_indicator_one (m mx), Measure.restrict_apply (m mx), inter_comm] at e
  refine e.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_ofNat (n := 3)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem integrate_good {q : ℝ → ℝ≥0∞} {P M : ℝ≥0∞}
    (mi : MeasurableSet I) (mx : MeasurableSet X)
    (good : ∀ z ∈ I, z ∉ X → q z ≤ P) (all : ∀ z, q z ≤ M) :
    (∫⁻ z in I, q z) ≤ P * volume I + M * volume X := by
  rw [← lintegral_add_compl (μ := volume.restrict I) q mx, add_comm]
  refine add_le_add ?_ ?_
  · rw [Measure.restrict_restrict mx.compl]
    calc
      _ ≤ ∫⁻ _ in Xᶜ ∩ I, P :=
        setLIntegral_mono' (mx.compl.inter mi) (fun z hz => good z hz.2 hz.1)
      _ ≤ ∫⁻ _ in I, P := lintegral_mono_set inter_subset_right
      _ = _ := setLIntegral_const _ _
  rw [Measure.restrict_restrict mx]
  exact (lintegral_mono all).trans ((lintegral_mono_set inter_subset_left).trans_eq
    (setLIntegral_const _ _))

/-- Both fits use the limiting slopes on the target interval. They may
fail on separate sets A and B, measured in their own columns. -/
theorem centers {F : TransverseFlow (dir.sectionVelocity (capVelocity tile δ)) l}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (budget : EntryBudget tile δ dir F r D)
    (hv : ContDiff ℝ 1 (dir.sectionVelocity (capVelocity tile δ)))
    (hy : y ∈ Icc l r) (ht : t ∈ Icc l r) (pd : 0 < d)
    (nu : 0 ≤ u) (su : u ≤ 1 / 2) (mx : MeasurableSet X)
    (safe : ∀ z ∈ Icc 0 L \ X, Safe F D y (1 / d) u (1 / d * u) z)
    (mi : MeasurableSet I) (sub : I ⊆ Icc 0 L)
    {A B : Set ℝ} (ma : MeasurableSet A) (mb : MeasurableSet B)
    {ε : ℝ} (ne : 0 ≤ ε)
    (first : ∀ z ∈ I, z ∉ A → Fit (phaseSection tile dir y) a d z ε)
    (last : ∀ z ∈ I, z ∉ X → move F y t z ∉ B →
      Fit (phaseSection tile dir t) b d (move F y t z) ε) :
    (∫⁻ z in I, meanDeviation (ratio F y t) ((b - a) * d) d z) ≤
      ENNReal.ofReal (ε + (6 + 4 * Real.pi * |b|) * u) * volume I +
      2 * (volume X + volume A + 3 * volume B) := by
  let G := Icc 0 L \ X
  have mg : MeasurableSet G := measurableSet_Icc.diff mx
  let T := G ∩ move F y t ⁻¹' B
  have m := move_measurable F hv y t
  have mt : MeasurableSet T := mg.inter (m mb)
  have pay : volume (X ∪ A ∪ T) ≤ volume X + volume A + 3 * volume B :=
    (measure_union_le ..).trans (add_le_add (measure_union_le ..)
      (exceptional_centers budget hv hy ht nu su mg safe mb))
  refine le_trans (integrate_good mi ((mx.union ma).union mt) ?_
    (fun z => deviation_le_two pd _ z (fun x => (ratio_unit F y t x).le)))
    (add_le_add le_rfl (mul_le_mul_right pay _))
  intro z hz out
  have zx : z ∉ X := fun h => out (.inl (.inl h))
  have zg : z ∈ G := ⟨sub hz, zx⟩
  have left := first z hz (fun h => out (.inl (.inr h)))
  have right := last z hz zx (fun h => out (.inr ⟨zg, h⟩))
  have moved := right.transport budget hv hy ht pd nu (by linarith) ne
    (norm_phaseSection tile dir t) (safe z zg)
  apply (pair_fit pd ne (by positivity) (measurable_phaseSection hd dir y)
    (norm_phaseSection tile dir y) left moved).trans_eq
  exact congrArg ENNReal.ofReal (by ring)

end SquarePacking.Deficiency.WallPhase
