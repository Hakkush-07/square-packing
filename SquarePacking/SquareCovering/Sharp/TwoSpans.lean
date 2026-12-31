module

public import SquarePacking.SquareCovering.Sharp.SpanSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The paired covering estimate with one sample and one budget per direction -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable {Q : ↥I → WindowProfile} {μ : ℝ} {Y : ℝ → ℝ} {U : Set ℝ}

open WastedSpace.SharpWaste.Charging
variable {d β C M e α : ℝ} {joint lines : ℝ≥0∞} {g : Point → ℝ≥0∞}
open WastedSpace.SharpWaste.Restart
variable {s' E α' τ θ Z : ℝ} {area flux : ℝ≥0∞} {R : Finset Life}
    {G : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s'}
    {q : ↥R → ℝ} {P : ↥R → WindowProfile} {ν : ↥R → Measure ℝ}

theorem SpanSample.retained_moment
    (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ) :
    ENNReal.ofReal (2 * Δ - 4 * σ) ≤ ENNReal.ofReal (A + ε / 2) * firstMoment t L δ a S := by
  obtain ⟨energy, bound, _⟩ := data.line.retained data.ph
    (show |p| ≤ J by simpa only [abs_of_pos data.pp] using data.step)
  apply energy.trans
  rw [firstMoment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' data.line.measurable
  intro y hy
  have cap := (bound y hy).2
  rw [← ENNReal.ofReal_mul ((abs_nonneg _).trans cap)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right cap (abs_nonneg _)

/-- Both spans of (6.1) on one sample. The first term on the right contains
only the explicit errors. The horizontal charge counts the entire high
variation once, with factor 1/2, and the vertical measure is used once. -/
theorem two_spans (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
    (short : ShortAccount G q P ν K α' e τ Z area)
    (c : Covers t (rect L L)) (env : ∀ y, envelope t (a, y) ≤ T) (small : T ≤ δ)
    (limit : T ≤ μ) (pw : 0 < W) (fits : OnGrid F r W Q)
    (left : s ≤ -12) (right : L + 13 ≤ r)
    (cap : p * (A + ε / 2) ≤ C) (sc : C ≤ 1 / 4)
    (nr : 0 ≤ ρ) (se : 4 * H + ρ ≤ 1 / 2) (pd : 0 < d) (nb : 0 ≤ β)
    (flat : FlatOn F a p S M e α) (cut : 3 * α * e ≤ β) (step : p ≤ 1 / e ^ 2)
    (test : PairLimit (fun z => ‖vector t L δ z‖)
      (fun z => ‖vector t L δ z‖ ∈ Icc (3 * α * e) K ∧ horizontalFlat (complete t L) M e α z)
      (3 / e ^ 2) joint)
    (cost : (∫ y, D y) ≤ E) (room : p + 2 * E < J)
    (inside : ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
      move F a u z ∈ Icc 0 L)
    (traces : FlatOn F a p S 10 e α') (band : 3 * α' * e ≤ 2 * β)
    (nk : 0 ≤ K) (space : 0 ≤ B) (nt : 0 ≤ θ) (slack : τ ≤ θ * β)
    (mg : Measurable g) (ig : (∫⁻ z, g z) ≤ lines)
    (hor : Controlled (fun z => ‖vector t L δ z‖) g)
    (vert : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap))
    (cf : (∫⁻ u, lineFlux (TransportDirection.vertical.sectionVelocity (speed t L δ)) u) ≤ flux)
    (fin : ∀ i, highVar F W μ Q (Icc (ends false) (ends true)) i ≠ ⊤) :
    ENNReal.ofReal (2 * Δ - 4 * σ) ≤ ENNReal.ofReal (A + ε / 2) * firstMoment t L δ a S ∧
    2 * (ENNReal.ofReal p * firstMoment t L δ a S) ≤
      2 * comparisonCost C d β μ H K ρ p Z δ T η σ B θ (volume S) lines joint
        (gridError F W Q F.position) area flux 0 0 +
      ENNReal.ofReal (C / d) * (ENNReal.ofReal (1 + H) *
        ENNReal.ofReal (horizontalCost F W μ Q (ends false) (ends true))) +
      ENNReal.ofReal (d / 8 + β / 2) * (ENNReal.ofReal (1 + 4 * H) *
        (ENNReal.ofReal p * shortVariation G q P (2 * K) ν univ) / 2) := by
  obtain ⟨lo, hi⟩ := ends_order data.ha data.out
  have sub (j : Bool) : uIcc a (ends j) ⊆ Icc (ends false) (ends true) := by
    apply uIcc_subset_Icc ⟨lo, hi⟩
    cases j
    · exact ⟨le_rfl, lo.trans hi⟩
    exact ⟨lo.trans hi, le_rfl⟩
  have side (j : Bool) := data.span_bound
      short c env small limit pw fits left right cap sc nr se pd nb flat cut step (@test)
      cost room inside traces band nk space nt slack mg ig hor vert cf j (fun i =>
        ne_top_of_le_ne_top (fin i) (eVariationOn.mono _ (sub j)))
  refine ⟨data.retained_moment, ?_⟩
  rw [two_mul]
  exact (add_le_add (side false) (side true)).trans
    (comparison_add (charge_sum pw fits lo hi fin) (side_sum _ lo hi))

end SquarePacking.SquareCovering.Sharp
