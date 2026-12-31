module

public import SquarePacking.SquareCovering.Sharp.ColumnRate
public import SquarePacking.SquareCovering.Sharp.LowEnergy
public import SquarePacking.SquareCovering.Sharp.OptimalRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy and variation cuts before a column is sampled -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r W a T η A ε σ μ B D X : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {I : Finset ℤ} {Q : ↥I → WindowProfile}

theorem column_moment (c : Covers t (rect L L)) (hl : 0 ≤ L) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (nh : 0 ≤ η) (ps : 0 < σ)
    (small : (∫ p, min ‖vector t L δ p‖ η ^ 2) ≤ X * σ) :
    ∃ V : Set ℝ, volume V ≤ ENNReal.ofReal X ∧
      ∀ a ∉ V, smallMoment (fun y => ‖vector t L δ (a, y)‖) η ≤ ENNReal.ofReal σ := by
  obtain ⟨K, pk, ctrl⟩ := mass_control
  have ig := (smooth_integrals c hl pk.le (ctrl hl c) hp hs).1
  have cg := (vector_continuous t L hp hs).norm
  have it := truncated_integrable cg.measurable (fun _ => norm_nonneg _) ig (√η)
  unfold truncated at it
  rw [Real.sq_sqrt nh] at it
  obtain ⟨V, _, size, good⟩ := line_cuts ((cg.min continuous_const).pow 2)
    (fun _ => sq_nonneg _) it ps small .vertical
  exact ⟨V, size, fun y out => (good y out).2.2⟩

/-- The choice of the low cutoff is independent of the column, cap and shift.
Both moment tests use a fraction q of the board width. -/
theorem column_energy {q ε : ℝ} (pq : 0 < q) (pe : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ N ≥ (1 : ℝ), ∀ {L : ℝ}, N ≤ L →
      1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      let d := 1 / inverseScale L ^ 48
      let Δ := (⌈L⌉₊ : ℝ) - L
      ∃ V : Set ℝ, volume V ≤ ENNReal.ofReal ((ε + q) * L) ∧
        ∀ a ∈ Icc 0 L, a ∉ V →
        (∀ y, ‖vector t L δ (a, y)‖ = |column t L δ a y|) →
        (∀ y, |column t L δ a y| ≤ δ / 4) →
        ENNReal.ofReal ((2 - ε) * Δ) ≤ traceEnergy (column t L δ a) ∧
        smallMoment (fun y => ‖vector t L δ (a, y)‖) (η * d) ≤ ENNReal.ofReal (ε * Δ) := by
  obtain ⟨η, ph, M, hm, low⟩ := low_energy (mul_pos pq pe)
  obtain ⟨B, hb, high⟩ := smooth_straight_energy pe
  refine ⟨η, ph, max M (max (10 ^ 80) (B ^ 56)), hm.trans (le_max_left ..), ?_⟩
  intro L large far t c δ hp hs d Δ
  have hl := hm.trans ((le_max_left ..).trans large)
  have pl : 0 < L := by linarith
  have pd : 0 < Δ := pos_of_mul_pos_left (zero_lt_one.trans_le far)
    (by positivity : 0 ≤ L ^ (3 / 7 : ℝ))
  have hΔ : B ≤ Δ * L ^ (5 / 8 : ℝ) := by
    have big : B ^ 56 ≤ L := (le_max_right ..).trans ((le_max_right ..).trans large)
    have k : B ≤ L ^ (11 / 56 : ℝ) := by
      have h : B ≤ L ^ (1 / 56 : ℝ) := by
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by linarith) pl.le (by norm_num)]
        norm_num
        exact big
      exact h.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    have eq : Δ * L ^ (5 / 8 : ℝ) = Δ * L ^ (3 / 7 : ℝ) * L ^ (11 / 56 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add pl]
      norm_num
    rw [eq]
    exact k.trans (le_mul_of_one_le_left (by positivity) far)
  obtain ⟨U, _, fin, price, same⟩ := high ((le_max_left ..).trans
    ((le_max_right ..).trans large)) hΔ c
  have hlow := low ((le_max_left ..).trans large) far c hp hs
  have h : (∫ p, min ‖vector t L δ p‖ (η * d) ^ 2) ≤ q * L * (ε * Δ) :=
    hlow.trans_eq (by unfold Δ; ring)
  obtain ⟨V, size, below⟩ := column_moment c pl.le hp hs (by unfold d; positivity)
    (mul_pos pe pd) h
  have hu : volume U ≤ ENNReal.ofReal (ε * L) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal price)
    rw [measureReal_def, ENNReal.ofReal_toReal fin]
  refine ⟨U ∪ V, (measure_union_le ..).trans ((add_le_add hu size).trans_eq ?_), ?_⟩
  · rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  intro a ha out real bound
  obtain ⟨one, two⟩ := not_or.mp out
  refine ⟨?_, below a two⟩
  have act (y) (_ : y ∈ Icc 0 L) :
      ‖vector t L δ (TransportDirection.horizontal.physical (y, a))‖ ≤ δ / 4 :=
    (real y).trans_le (bound y)
  have energy : (2 - ε) * Δ ≤ ∫ y in Icc 0 L, ‖vector t L δ (a, y)‖ ^ 2 :=
    same a ha one .horizontal hp hs act
  have cont : Continuous (fun y => ‖vector t L δ (a, y)‖ ^ 2) :=
    ((vector_continuous t L hp hs).norm.comp
      ((continuous_const (y := a)).prodMk (continuous_id' (X := ℝ)))).pow 2
  apply (ENNReal.ofReal_le_ofReal energy).trans
  rw [ofReal_integral_eq_lintegral_ofReal cont.integrableOn_Icc
    (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [real, sq_abs]
  exact setLIntegral_le_lintegral _ _

end SquarePacking.SquareCovering.Sharp
