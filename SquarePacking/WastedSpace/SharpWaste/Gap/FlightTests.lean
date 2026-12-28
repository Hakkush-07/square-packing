module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BoxLabels
import Mathlib.Tactic.Linarith

/-! # Selecting travel times and physical boxes together -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {ι : Type} {tile : ι → UnitSquare} {δ T y h H B z u : ℝ}
    {d : TransportDirection} {D : ℝ → ℝ}

/-- This test concerns entering labels. The exception is measured on
the chosen column so it can be combined with the observation test. -/
theorem OffLines.entering (budget : EntryBudget tile δ d G T D)
    (hv : ContDiff ℝ 1 w) (hy : y ∈ Icc r T)
    {E a : ℝ} (mass : (∫ t, D t) ≤ E) (na : 0 ≤ a) {Q : ℝ → Prop} (test : OffLines a Q) :
    OffLines (a + E) (fun z => Q (G.label (z, y))) := by
  obtain ⟨U,mu,cu,ok⟩ := test
  have c : Continuous G.label := continuous_iff_continuousAt.mpr
    fun p => (G.hasFDerivAt_label hv p).continuousAt
  have sub : (fun z => G.label (z, y)) ⁻¹' U ⊆ G.position y '' U :=
    fun z hz => ⟨_,hz,G.position_label (z, y)⟩
  refine ⟨_,(c.comp (continuous_id'.prodMk continuous_const)).measurable mu,?_,
    fun _ hz => ok _ hz⟩
  rw [ENNReal.ofReal_add na ((integral_nonneg budget.nonneg).trans mass)]
  exact (measure_mono sub).trans ((budget.image hv mu hy).trans
    (add_le_add cu (ENNReal.ofReal_le_ofReal mass)))

/-- A single test for all nearby leaves, all entering abscissas and
every section of the physical neighborhood. -/
def FlightTest (F : TransverseFlow v s) (G : TransverseFlow w r)
    (T y h A B e : ℝ) (U : Set ℝ) (z : ℝ) :=
  let c := G.label (z, y)
  (∀ t ∈ Icc r T, let x := G.position t c
    volume (G.position t '' U ∩ Icc (x - h) (x + h)) ≤ ENNReal.ofReal e + ENNReal.ofReal B) ∧
  ∀ u, |u - z| ≤ h → ∀ l, leafX F G c l ∈ Icc r T →
    let a := leafTime F G c l
    let b := leafTime F G (G.label (u, y)) l
    |b - a| ≤ 2 * (|u - z| + 2 * B) ∧
      |b - a - (u - z)| ≤ 2 * B + 2 * A ^ 2 * (|u - z| + 2 * B)

theorem flight_tests (pair : TransversePair F G)
    (budget : EntryBudget tile δ d G T D) (hy : y ∈ Icc r T)
    (ph : 0 < h) (pb : 0 < B) (small : B ≤ h)
    {A : ℝ} (pa : 0 ≤ A) (slow : ∀ p, |v p| ≤ A) (low : A ^ 2 ≤ 1 / 2)
    {E a e : ℝ} (mass : (∫ t, D t) ≤ E) (na : 0 ≤ a) (pe : 0 < e)
    {U : Set ℝ} (mu : MeasurableSet U)
    (size : ENNReal.ofReal (2 * (2 * h)) * volume U ≤ ENNReal.ofReal e * ENNReal.ofReal a) :
    OffLines (E / 1 + 2 * (2 * h) * E / B + E + (a + E)) (FlightTest F G T y h A B e U) := by
  have me := (integral_nonneg budget.nonneg).trans mass
  have first : OffLines _ (Safe G D y h 1 B) :=
    safe_exclusion budget pair.other hy ph pb zero_lt_one mass
  have second := (near_labels mu pe size).entering budget pair.other hy mass na
  obtain ⟨X,mx,cx,ok⟩ := first.both second (by positivity) (by positivity)
  refine ⟨X,mx,cx,fun z hz => ?_⟩
  obtain ⟨safe,near⟩ := ok z hz
  exact ⟨fun _ ht => physical_labels budget pair.other ht ph small safe.2 mu near,
    fun _ hu _ start => flight_bounds low (pair.flight budget hy ph small safe hu pa slow start)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
