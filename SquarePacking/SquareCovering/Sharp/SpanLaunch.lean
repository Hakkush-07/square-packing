module

public import SquarePacking.SquareCovering.Sharp.SampleChoice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common height exclusions and the joint estimate at the covering scales -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans

def launchLoss (x E Z K : ℝ) :=
  rowLoss (2 * (9 * E * x ^ 23 + 2 * (x ^ 26 + E))) Z E K

/-- Exterior starts admitting both path tests, for every later choice of column. -/
def SpanStart {n : ℕ} (t : Fin n → UnitSquare) (L x δ α β T₀ M s : ℝ) : Prop :=
  let e := 1 / x ^ 24
  let K := T₀ * e
  let E := transportFactor * (n - L ^ 2 : ℝ)
  s ≤ -(x ^ 25 + 11) → ∀ r ≥ L + (x ^ 25 + 11),
  ∀ F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s,
  ∃ (D : ℝ → ℝ) (ends : Bool → ℝ), (∫ y, D y) ≤ E ∧
  ∀ {a p Z J Δ T η A ε σ ρ : ℝ} {w : ℝ → ℝ} {I : Finset ℤ},
  a ∈ Icc 0 L → GridCover F r (x ^ 8) Z I → 0 ≤ Z → 0 < η → K ≤ 1 / 2 →
  2 * x ^ 25 ≤ p → p ≤ x ^ 48 → p + 2 * E < J →
  (∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal (launchLoss x E Z K) →
    ∃ S : Set ℝ, Disjoint S U ∧ ChosenColumn (column t L δ a) w S L J Δ T η A ε σ ∧
      RatioAt t L δ a p ρ S) →
  ∃ S, SpanSample F r D ends I a p (1 / x ^ 17) K (x ^ 8) (2 * x ^ 25) S w J Δ T η A ε σ ρ ∧
    FlatOn F a p S 10 e α ∧ FlatOn F a p S M e β ∧
    ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
      move F a u z ∈ Icc 0 L

/-- Choose the constants before the column. The only sampling input is the
exclusion clause of one_column at the displayed loss. All trajectories
needed for both comparisons then exist on the same retained set. -/
theorem span_launch {α β T₀ ε₀ : ℝ} (ha : 0 < α) (hb : 0 < β) (sb : β ≤ 1 / 4)
    (pt : 0 < T₀) (pe : 0 < ε₀) :
    ∃ X M : ℝ, 5 ≤ X ∧ 10 ≤ M ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      X ≤ x → 0 < δ → δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      let e := 1 / x ^ 24
      let K := T₀ * e
      PairLimit (fun z => ‖vector t L δ z‖)
        (fun z => ‖vector t L δ z‖ ∈ Icc (3 * β * e) K ∧ horizontalFlat (complete t L) M e β z)
        (3 / e ^ 2) (ENNReal.ofReal (ε₀ * (n - L ^ 2 : ℝ) / e ^ 2)) ∧
      ∀ᵐ s : ℝ, SpanStart t L x δ α β T₀ M s := by
  obtain ⟨H, M, e₀, _, hm, p₀, pairs⟩ :=
    covering_pairs hb sb pt.le (by norm_num : (1 : ℝ) ≤ 3) pe
  obtain ⟨X, big, first⟩ := regular_rows le_rfl ha
  obtain ⟨Y, _, second⟩ := regular_rows hm hb
  refine ⟨max (max X Y) (max (1 / e₀) H), M, big.trans
    ((le_max_left _ _).trans (le_max_left ..)), hm, ?_⟩
  intro n t L x δ c hl opt large hp hd small e K
  let E := transportFactor * (n - L ^ 2 : ℝ)
  obtain ⟨both, more⟩ := max_le_iff.mp large
  obtain ⟨hx, hy⟩ := max_le_iff.mp both
  obtain ⟨bound, cap⟩ := max_le_iff.mp more
  have ox : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have pos : 0 < e := by unfold e; positivity
  have se : e ≤ e₀ := by
    unfold e
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ p₀).mp (bound.trans (le_self_pow₀ ox (by decide : (24 : ℕ) ≠ 0)))
  have room : H * e ≤ δ / 4 := by
    apply (mul_le_mul_of_nonneg_right cap pos.le).trans
    rw [show x * e = 1 / x ^ 23 by unfold e; field_simp]
    exact (one_div_le_one_div_of_le (by positivity) (power_mono ox (by decide : 17 ≤ 23))).trans
      small
  refine ⟨fun {_ _} => pairs c hl opt hp hd pos se room, ?_⟩
  obtain ⟨_, _, ctrl⟩ := mass_control
  have pi : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have cv := (flow c hl (ctrl hl c) hp pi .horizontal).1
  obtain ⟨ends, out⟩ := outer_ends c hl opt
  filter_upwards [first c hl opt hx hp hd small, second c hl opt hy hp hd small]
    with s pass₁ pass₂
  unfold SpanStart
  intro _ _ _ hs r hr F
  have grow : 0 < x ^ 25 := by positivity
  have sub : Icc (-10 : ℝ) (L + 10) ⊆ Icc s r := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨D, budget, cost, rows⟩ := pass₁ hs r hr F
  obtain ⟨_, _, _, rows'⟩ := pass₂ hs r hr F
  refine ⟨D, ends, cost, ?_⟩
  intro a p Z J Δ T η A ε σ ρ w I sample grid nz ph sk low high margin choose
  obtain ⟨V, _, size, good⟩ := rows a sample
  obtain ⟨U, _, size', good'⟩ := rows' a sample
  have ne : 0 ≤ E := (integral_nonneg budget.nonneg).trans cost
  have loss : volume (V ∪ U) ≤ ENNReal.ofReal (2 * (9 * E * x ^ 23 + 2 * (x ^ 26 + E))) := by
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add size size')
  refine sample_choice hp pi cv sub sample out budget cost (by positivity) (by linarith)
    (mul_pos pt pos) sk (by linarith) margin ph low grid nz (by positivity) loss ?_ choose
  intro y hy no
  obtain ⟨keep, flat, space⟩ := good y hy fun m => no (.inl m)
  exact ⟨keep, flat, (good' y hy fun m => no (.inr m)).2.1,
    fun z step => space z (step.trans_le high)⟩

end SquarePacking.SquareCovering.Sharp
