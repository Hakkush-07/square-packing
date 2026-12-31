module

public import SquarePacking.SquareCovering.Sharp.SpanPhase
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed phase target and the cost of wraps on a covering span -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a b x u y H p J E T η A ε σ Δ ρ : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {S : Set ℝ} {w : ℝ → ℝ} {right : Bool}


def partner (f : ℝ → ℝ) (right : Bool) (p : ℝ) :=
  signShift f (stepSize .vertical right p)

theorem partner_step (f : ℝ → ℝ) (right : Bool) (pp : 0 < p) (y : ℝ) :
    |partner f right p y - y| = p := (signShift_step ..).trans (step_abs _ _ pp)

theorem RatioAt.step (inc : RatioAt t L δ a p ρ S) (hy : y ∈ S)
    (pp : 0 < p) (right : Bool) :
    let z := partner (column t L δ a) right p y
    let Φ := physicalPhase t L .horizontal
    ‖Φ (a, z) - Φ (a, y) * gridPhase (directed right (p * |column t L δ a y|))‖ ≤ ρ := by
  intro z Φ
  have step : |z - y| = p := partner_step _ _ pp _
  have off : z - y ∈ ({p, -p} : Set ℝ) := by
    rcases le_total 0 (z - y) with m|m
    · rw [abs_of_nonneg m] at step
      exact .inl step
    rw [abs_of_nonpos m] at step
    exact .inr (mem_singleton_iff.mpr (by linarith))
  obtain ⟨unit, h⟩ := inc y hy
  have k := h (z - y) off
  change ‖Φ (a, y + (z - y)) / Φ (a, y) - _‖ ≤ ρ at k
  rw [show y + (z - y) = z by ring, show -(z - y) * column t L δ a y =
    directed right (p * |column t L δ a y|) from step_target .vertical right p _ _] at k
  have nn : Φ (a, y) ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖Φ (a, y)‖ = 1 from unit]; simp)
  rw [← mul_one ‖_‖, ← show ‖Φ (a, y)‖ = 1 from unit, ← norm_mul, sub_mul,
    div_mul_cancel₀ _ nn, mul_comm (gridPhase _)] at k
  exact k

theorem OuterEnd.rise_bound {K C : ℝ}
    (out : OuterEnd t L b right) (ha : a ∈ Icc 0 L)
    (sub : Icc (-10 : ℝ) (L + 10) ⊆ Icc s r)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (sh : H ≤ 1)
    (cost : TransportBound t L δ H .horizontal F r D)
    (inc : RatioAt t L δ a p ρ S) (hy : y ∈ S) (pp : 0 < p)
    (cap : p * |column t L δ a y| ≤ C) (sc : C ≤ 1 / 4) (sk : K ≤ 1 / 2)
    (nr : 0 ≤ ρ) (se : 4 * H + ρ ≤ 1 / 2)
    (data : ∀ z, |z - y| = p ∨ z = y → D (F.label (z, a)) ≤ H ∧
      D (F.label (z, a)) ≤ K ∧ EndMatch F a b right z) :
    let z := partner (column t L δ a) right p y
    ENNReal.ofReal (p * |column t L δ a y|) ≤
      (∫⁻ v in uIcc a b, ENNReal.ofReal (rise (pathTilt F a y v) (pathTilt F a z v))) +
      ENNReal.ofReal ((4 * H + ρ) / 4) + ENNReal.ofReal (4 * C * K) *
        ∫⁻ v in uIcc a b, ENNReal.ofReal (difference (pathTilt F a y v) (pathTilt F a z v)) := by
  intro z
  obtain ⟨dy, ky, ey⟩ := data y (.inr rfl)
  obtain ⟨dz, kz, ez⟩ := data z (.inl (partner_step _ _ pp _))
  obtain ⟨iy, py⟩ := out.gain ha sub hp hs sh cost dy ey
  obtain ⟨iz, pz⟩ := out.gain ha sub hp hs sh cost dz ez
  have unit : ‖exteriorPhase L right‖ = 1 := by
    unfold exteriorPhase
    split <;> simp [norm_gridPhase]
  have phase := phase_pair unit py pz (inc.step hy pp right)
  have nh := (cost.nonneg _).trans dy
  refine wrap_integral (u := pathTilt F a y) (v := pathTilt F a z)
    measurableSet_uIcc iy iz ((cost.nonneg _).trans ky) sk ?_ phase
    (mul_nonneg pp.le (abs_nonneg _)) cap sc (by positivity) se
  intro v hv
  have hv' := sub (out.sub ha hv)
  exact ⟨⟨norm_nonneg _, (cost.angle _ _ hv').1.trans ky⟩,
    ⟨norm_nonneg _, (cost.angle _ _ hv').1.trans kz⟩⟩

end SquarePacking.SquareCovering.Sharp
